/* Đọc ảnh đĩa RVZ (định dạng nén của Dolphin) của đĩa Wii trong trình duyệt, cho ra đúng từng byte ISO gốc
 * (khớp bản Redump). Chuyển từ fe10lib/rvz.py + wiidisc.write_original_iso:
 *   - vùng ngoài phân vùng (header, bảng phân vùng, ticket/TMD/H3, đệm): đọc thô, dữ liệu đệm (junk) sinh lại
 *     từ hạt giống như LaggedFibonacciGenerator của Dolphin;
 *   - dữ liệu phân vùng: RVZ lưu đã giải mã, bỏ khối hash; dựng lại từng nhóm 2 MB: tính cây hash SHA-1,
 *     áp ngoại lệ hash lưu trong RVZ, mã hóa AES-128-CBC bằng khóa phân vùng lưu trong RVZ
 *     (không cần khóa chung của Wii).
 * Định dạng: docs/WiaAndRvz.md của Dolphin. Nén zstd (mặc định của Dolphin) hoặc không nén.
 * Cần fzstd.js, wiicrypto.js. Dùng chung cho Web Worker và bản thử (tools/web_patch_test.py).
 */
"use strict";

var RVZ_K = 521, RVZ_J = 32, RVZ_BLOCK = 0x8000;
var WII_SECTOR = 0x8000, WII_SECTOR_DATA = 0x7C00, WII_GROUP_SECTORS = 64;
var WII_GROUP = WII_SECTOR * WII_GROUP_SECTORS, WII_GROUP_DATA = WII_SECTOR_DATA * WII_GROUP_SECTORS;

function RvzLfg(seed) {                   // seed: Uint8Array 68 byte (17 từ 32 bit big-endian)
  var b = new Uint32Array(RVZ_K), i;
  for (i = 0; i < 17; i++)
    b[i] = ((seed[i * 4] << 24) | (seed[i * 4 + 1] << 16) | (seed[i * 4 + 2] << 8) | seed[i * 4 + 3]) >>> 0;
  for (i = 17; i < RVZ_K; i++) b[i] = ((b[i - 17] << 23) ^ (b[i - 16] >>> 9) ^ b[i - 1]) >>> 0;
  for (i = 0; i < RVZ_K; i++) b[i] = ((b[i] & 0xFF00FFFF) | ((b[i] >>> 2) & 0x00FF0000)) >>> 0;
  this.b = b;
  this.bytes = new Uint8Array(RVZ_K * 4);
  for (i = 0; i < 4; i++) this.forward();
  this.pos = 0;
}
RvzLfg.prototype.forward = function () {
  var b = this.b, o = this.bytes, i;
  for (i = 0; i < RVZ_J; i++) b[i] ^= b[i + RVZ_K - RVZ_J];
  for (i = RVZ_J; i < RVZ_K; i++) b[i] ^= b[i - RVZ_J];
  for (i = 0; i < RVZ_K; i++) {
    var v = b[i];
    o[i * 4] = v >>> 24; o[i * 4 + 1] = v >>> 16; o[i * 4 + 2] = v >>> 8; o[i * 4 + 3] = v;
  }
};
RvzLfg.prototype.skip = function (n) {
  this.pos += n;
  while (this.pos >= RVZ_K * 4) { this.forward(); this.pos -= RVZ_K * 4; }
};
RvzLfg.prototype.take = function (out, at, n) {
  while (n > 0) {
    var k = Math.min(n, RVZ_K * 4 - this.pos);
    out.set(this.bytes.subarray(this.pos, this.pos + k), at);
    this.pos += k; at += k; n -= k;
    if (this.pos === RVZ_K * 4) { this.forward(); this.pos = 0; }
  }
};

function u16(a, p) { return (a[p] << 8) | a[p + 1]; }
function u32(a, p) { return ((a[p] << 24) | (a[p + 1] << 16) | (a[p + 2] << 8) | a[p + 3]) >>> 0; }
function u64(a, p) { return u32(a, p) * 4294967296 + u32(a, p + 4); }

/* readAt(pos, len) -> Promise<Uint8Array> (Blob/File, hoặc đọc theo khúc qua HTTP khi thử). */
function RvzReader(readAt) {
  this.readAt = readAt;
  this.cache = new Map();         // chỉ số nhóm RVZ -> dữ liệu đã giải nén
  this.exc = new Map();           // chỉ số nhóm RVZ (phân vùng) -> [{sector, off, hash}]
  this.wiiCache = new Map();      // "phân vùng:nhóm 2 MB" -> byte trên đĩa đã mã hóa
  this.aes = new Map();
}

/* Đọc header; trả về {gameId, discVersion, isoSize, wii}. Ném lỗi tiếng Việt nếu không đọc được. */
RvzReader.prototype.open = async function () {
  var head = await this.readAt(0, 0x48);
  if (head[0] !== 0x52 || head[1] !== 0x56 || head[2] !== 0x5A || head[3] !== 1)
    throw new Error("không phải file RVZ");
  var discSize = u32(head, 0x0C);
  this.isoSize = u64(head, 0x24);
  var d = await this.readAt(0x48, discSize);
  var discType = u32(d, 0), comp = u32(d, 4), i;
  this.chunk = u32(d, 12);
  if (discType !== 1 && discType !== 2) throw new Error("RVZ có loại đĩa lạ");
  this.wii = discType === 2;
  if (comp !== 5 && comp !== 0)
    throw new Error("RVZ dùng kiểu nén chưa hỗ trợ (chỉ zstd, mặc định của Dolphin). Hãy đổi lại bằng Dolphin: Convert File → RVZ (zstd) hoặc ISO");
  this.zstd = comp === 5;
  this.dhead = d.subarray(0x10, 0x90);
  var nPart = u32(d, 0x90), partTSize = u32(d, 0x94), partOff = u64(d, 0x98);
  var nRaw = u32(d, 0xB4), rawOff = u64(d, 0xB8), rawSize = u32(d, 0xC0);
  var nGrp = u32(d, 0xC4), grpOff = u64(d, 0xC8), grpSize = u32(d, 0xD0);
  var raw = await this.table(rawOff, rawSize), grp = await this.table(grpOff, grpSize);
  this.raws = [];
  for (i = 0; i < nRaw; i++) {
    var off = u64(raw, i * 24), size = u64(raw, i * 24 + 8), skipped = off % RVZ_BLOCK;
    this.raws.push({ off: off - skipped, size: size + skipped, gidx: u32(raw, i * 24 + 16) });
  }
  this.groups = [];
  for (i = 0; i < nGrp; i++) this.groups.push([u32(grp, i * 12), u32(grp, i * 12 + 4), u32(grp, i * 12 + 8)]);
  // wia_part_t: khóa 16 byte + 2 × (sector đầu, số sector, chỉ số nhóm, số nhóm); bảng này không nén
  this.rvzParts = [];
  if (nPart) {
    var pt = await this.readAt(partOff, nPart * partTSize);
    for (i = 0; i < nPart; i++) {
      var e = pt.subarray(i * partTSize, (i + 1) * partTSize), pds = [];
      for (var j = 0; j < 2; j++)
        pds.push({ first: u32(e, 16 + j * 16), n: u32(e, 20 + j * 16), gidx: u32(e, 24 + j * 16) });
      this.rvzParts.push({ key: e.slice(0, 16), pds: pds });
    }
  }
  var id = "";
  for (i = 0; i < 6; i++) id += String.fromCharCode(this.dhead[i]);
  this.parts = [];
  if (this.wii) await this.openPartitions();
  return { gameId: id, discVersion: this.dhead[7], isoSize: this.isoSize, wii: this.wii };
};

RvzReader.prototype.table = async function (off, size) {
  var b = await this.readAt(off, size);
  return this.zstd ? fzstd.decompress(b) : b;
};

/* Bảng phân vùng của đĩa Wii (0x40000) -> this.parts: [{start, end, nSec, key, pds}] theo vị trí vùng dữ liệu. */
RvzReader.prototype.openPartitions = async function () {
  for (var g = 0; g < 4; g++) {
    var h = await this.readRaw(0x40000 + g * 8, 8), n = u32(h, 0), toff = u32(h, 4) * 4;
    if (!n) continue;
    var tbl = await this.readRaw(toff, n * 8);
    for (var i = 0; i < n; i++) {
      var off = u32(tbl, i * 8) * 4;
      var ph = await this.readRaw(off, 0x2C0);
      var start = off + u32(ph, 0x2B8) * 4, size = u32(ph, 0x2BC) * 4, rp = null;
      for (var k = 0; k < this.rvzParts.length; k++)
        if (this.rvzParts[k].pds[0].first === start / WII_SECTOR) { rp = this.rvzParts[k]; break; }
      if (!rp) throw new Error("RVZ hỏng: không có dữ liệu cho phân vùng ở 0x" + off.toString(16));
      this.parts.push({ index: this.parts.length, start: start, end: start + size, nSec: size / WII_SECTOR,
                        key: rp.key, pds: rp.pds });
    }
  }
  this.parts.sort(function (a, b) { return a.start - b.start; });
};

/* Dữ liệu một nhóm (chunk) RVZ đã giải nén, dài `expected` byte; `dataOffset`: vị trí của dữ liệu này trên
 * đĩa (vùng thô) hoặc trong dữ liệu phân vùng đã bỏ hash (phân vùng), để sinh lại đệm đúng chỗ. */
RvzReader.prototype.group = async function (gidx, expected, dataOffset, partition) {
  if (this.cache.has(gidx)) return this.cache.get(gidx);
  var g = this.groups[gidx], compressed = (g[1] & 0x80000000) !== 0, size = g[1] & 0x7FFFFFFF, packed = g[2];
  var out;
  if (size === 0) out = new Uint8Array(expected);
  else {
    var raw = await this.readAt(g[0] * 4, size);
    if (compressed) raw = fzstd.decompress(raw);
    var p = 0;
    if (partition) {
      // danh sách ngoại lệ hash: chunk < 2 MB có một danh sách (offset tính từ khối hash đầu của chunk),
      // chunk ≥ 2 MB có chunk/2 MB danh sách (mỗi danh sách cho 64 sector)
      var lists = Math.max(1, Math.floor(this.chunk / 0x200000)), exc = [];
      for (var j = 0; j < lists; j++) {
        var n = u16(raw, p);
        for (var k = 0; k < n; k++) {
          var q = p + 2 + k * 22, off = u16(raw, q);
          exc.push({ sector: j * 64 + Math.floor(off / 0x400), off: off % 0x400, hash: raw.slice(q + 2, q + 22) });
        }
        p += 2 + n * 22;
      }
      if (exc.length) this.exc.set(gidx, exc);
      if (!compressed) p = (p + 3) & ~3;
    }
    if (packed) {
      out = new Uint8Array(expected);
      var m = 0;
      while (m < expected && p < raw.length) {
        var len = u32(raw, p);
        p += 4;
        if (len & 0x80000000) {                       // đoạn đệm: hạt giống 68 byte, sinh lại
          len = len & 0x7FFFFFFF;
          var lfg = new RvzLfg(raw.subarray(p, p + 68));
          lfg.skip((dataOffset + m) % RVZ_BLOCK);
          lfg.take(out, m, len);
          p += 68;
        } else {
          out.set(raw.subarray(p, p + len), m);
          p += len;
        }
        m += len;
      }
    } else out = raw.subarray(p, p + expected);
  }
  if (this.cache.size > 96) this.cache.clear();
  this.cache.set(gidx, out);
  return out;
};

/* Đọc vùng thô của ảnh đĩa (ngoài dữ liệu phân vùng Wii). */
RvzReader.prototype.readRaw = async function (pos, size) {
  var out = new Uint8Array(size), at = 0, end = pos + size;
  while (pos < end) {
    if (pos < 0x80) {
      var t = Math.min(end, 0x80) - pos;
      out.set(this.dhead.subarray(pos, pos + t), at);
      pos += t; at += t;
      continue;
    }
    var r = null;
    for (var i = 0; i < this.raws.length; i++)
      if (this.raws[i].off <= pos && pos < this.raws[i].off + this.raws[i].size) { r = this.raws[i]; break; }
    if (!r) throw new Error("RVZ hỏng: vị trí 0x" + pos.toString(16) + " không có dữ liệu");
    var rel = pos - r.off, gi = Math.floor(rel / this.chunk), inChunk = rel % this.chunk;
    var len = Math.min(this.chunk, r.size - gi * this.chunk);
    var data = await this.group(r.gidx + gi, len, r.off + gi * this.chunk, false);
    var take = Math.min(end - pos, len - inChunk);
    out.set(data.subarray(inChunk, inChunk + take), at);
    pos += take; at += take;
  }
  return out;
};

/* Dữ liệu đã giải mã của `count` sector từ sector `first` (tính trong phân vùng), đệm 0 tới cỡ nhóm 2 MB,
 * kèm ngoại lệ hash [{sector (trong khúc này), off, hash}]. */
RvzReader.prototype.partSectors = async function (part, first, count) {
  var spc = this.chunk / WII_SECTOR, base = part.pds[0].first, data = new Uint8Array(WII_GROUP_DATA), exc = [];
  for (var i = 0; i < part.pds.length; i++) {
    var pd = part.pds[i], f = pd.first - base;            // sector đầu của mục này, tính trong phân vùng
    var lo = Math.max(first, f), hi = Math.min(first + count, f + pd.n);
    if (lo >= hi) continue;
    for (var gi = Math.floor((lo - f) / spc); gi < Math.ceil((hi - f) / spc); gi++) {
      var cs = f + gi * spc, secs = Math.min(spc, pd.n - gi * spc);  // sector đầu và số sector của chunk
      var chunk = await this.group(pd.gidx + gi, secs * WII_SECTOR_DATA, cs * WII_SECTOR_DATA, true);
      var a = Math.max(cs, first), b = Math.min(cs + secs, first + count);
      data.set(chunk.subarray((a - cs) * WII_SECTOR_DATA, (b - cs) * WII_SECTOR_DATA), (a - first) * WII_SECTOR_DATA);
      var ex = this.exc.get(pd.gidx + gi) || [];
      for (var k = 0; k < ex.length; k++) {
        var s = cs + ex[k].sector;
        if (s >= first && s < first + count) exc.push({ sector: s - first, off: ex[k].off, hash: ex[k].hash });
      }
    }
  }
  return { data: data, exc: exc };
};

/* Khối hash 0x400 của từng sector trong nhóm (n sector) theo cây H0/H1/H2, rồi áp ngoại lệ. */
function wiiHashGroup(data, n, exc) {
  var H0 = new Uint8Array(WII_GROUP_SECTORS * 0x26C), H1 = new Uint8Array(8 * 0xA0), H2 = new Uint8Array(0xA0);
  var s, i, g;
  for (s = 0; s < WII_GROUP_SECTORS; s++)
    for (i = 0; i < 31; i++) sha1Into(data, s * WII_SECTOR_DATA + i * 0x400, 0x400, H0, s * 0x26C + i * 20);
  for (s = 0; s < WII_GROUP_SECTORS; s++) sha1Into(H0, s * 0x26C, 0x26C, H1, (s >> 3) * 0xA0 + (s & 7) * 20);
  for (g = 0; g < 8; g++) sha1Into(H1, g * 0xA0, 0xA0, H2, g * 20);
  var blocks = new Uint8Array(n * 0x400);
  for (s = 0; s < n; s++) {
    blocks.set(H0.subarray(s * 0x26C, (s + 1) * 0x26C), s * 0x400);
    blocks.set(H1.subarray((s >> 3) * 0xA0, ((s >> 3) + 1) * 0xA0), s * 0x400 + 0x280);
    blocks.set(H2, s * 0x400 + 0x340);
  }
  for (i = 0; i < exc.length; i++)
    if (exc[i].sector < n) blocks.set(exc[i].hash, exc[i].sector * 0x400 + exc[i].off);
  return blocks;
}

/* Bộ mã hóa AES-128-CBC của một phân vùng: WebCrypto nếu có (nhanh), không thì AES JS (wiicrypto.js).
 * enc(iv, src) -> Promise<Uint8Array> cùng độ dài src. */
RvzReader.prototype.cipher = async function (part) {
  if (this.aes.has(part.index)) return this.aes.get(part.index);
  var enc, subtle = (typeof crypto !== "undefined" && crypto.subtle) ? crypto.subtle : null;
  if (subtle && !this.noSubtle) {
    var k = await subtle.importKey("raw", part.key, { name: "AES-CBC" }, false, ["encrypt"]);
    enc = async function (iv, src) {     // WebCrypto luôn thêm 16 byte đệm PKCS#7 ở cuối: bỏ đi
      return new Uint8Array(await subtle.encrypt({ name: "AES-CBC", iv: iv }, k, src), 0, src.length);
    };
  } else {
    var rk = aesExpandKey(part.key);
    enc = async function (iv, src) {
      var out = new Uint8Array(src.length);
      aesCbcEncrypt(rk, iv, src, 0, src.length, out, 0);
      return out;
    };
  }
  this.aes.set(part.index, enc);
  return enc;
};

/* Byte trên đĩa (đã mã hóa) của nhóm 2 MB thứ g trong phân vùng. */
RvzReader.prototype.wiiGroup = async function (part, g) {
  var key = part.index + ":" + g;
  if (this.wiiCache.has(key)) return this.wiiCache.get(key);
  var n = Math.min(WII_GROUP_SECTORS, part.nSec - g * WII_GROUP_SECTORS);
  var sd = await this.partSectors(part, g * WII_GROUP_SECTORS, n);
  var blocks = wiiHashGroup(sd.data, n, sd.exc), enc = await this.cipher(part), zero = new Uint8Array(16);
  var out = new Uint8Array(n * WII_SECTOR), s;
  var eh = await Promise.all(Array.from({ length: n }, function (_, s) {
    return enc(zero, blocks.subarray(s * 0x400, (s + 1) * 0x400));
  }));
  var ed = await Promise.all(eh.map(function (h, s) {
    return enc(h.slice(0x3D0, 0x3E0), sd.data.subarray(s * WII_SECTOR_DATA, (s + 1) * WII_SECTOR_DATA));
  }));
  for (s = 0; s < n; s++) {
    out.set(eh[s], s * WII_SECTOR);
    out.set(ed[s], s * WII_SECTOR + 0x400);
  }
  if (this.wiiCache.size >= 4) this.wiiCache.delete(this.wiiCache.keys().next().value);   // bỏ nhóm cũ nhất
  this.wiiCache.set(key, out);
  return out;
};

/* Đọc `size` byte của ISO gốc từ vị trí `pos` (đĩa Wii: dựng lại cả dữ liệu phân vùng đã mã hóa). */
RvzReader.prototype.read = async function (pos, size) {
  if (!this.wii) return this.readRaw(pos, size);
  var out = new Uint8Array(size), at = 0, end = pos + size;
  while (pos < end) {
    var part = null, next = end;
    for (var i = 0; i < this.parts.length; i++) {
      var p = this.parts[i];
      if (p.start <= pos && pos < p.end) { part = p; break; }
      if (p.start > pos && p.start < next) next = p.start;
    }
    var take;
    if (part) {
      var g = Math.floor((pos - part.start) / WII_GROUP), gs = part.start + g * WII_GROUP;
      var data = await this.wiiGroup(part, g);
      take = Math.min(end - pos, gs + data.length - pos);
      out.set(data.subarray(pos - gs, pos - gs + take), at);
    } else {
      take = next - pos;
      out.set(await this.readRaw(pos, take), at);
    }
    pos += take; at += take;
  }
  return out;
};

if (typeof module !== "undefined") module.exports = { RvzReader: RvzReader };
