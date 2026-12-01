/* Web Worker của trình vá: nhận dạng file người chơi chọn (ISO hoặc RVZ của đĩa Wii), kiểm tra, rồi giải mã
 * bản vá và gửi từng khúc ISO mới về trang để ghi. Không gì rời khỏi máy người chơi. Giao tiếp:
 *   trang → worker: {cmd: "check", file, expect}  |  {cmd: "patch", file, patchUrl, expect}  |  {cmd: "ack"}
 *                   (bản thử tools/web_patch_test.py gửi `url` thay cho `file`: đọc theo khúc qua HTTP Range)
 *   worker → trang: {type: "progress", phase, done, total}
 *                   {type: "checked", ok, kind, reason, crc32, gameId, discVersion}
 *                   {type: "chunk", data} (chờ "ack" mới gửi tiếp) | {type: "done", size, crc32} | {type: "error", message}
 * kind: "iso" | "rvz" | "wbfs" | "wia" | "gcz" | "ciso" | "nkit" | "gc" | "khac".
 * reason (khi ok = false): "size" | "crc" | "game" | "rev" | "format".
 */
"use strict";
importScripts("vcdiff.js", "fzstd.js", "wiicrypto.js", "rvz.js");

var file = null, url = null, ackResolve = null;
var CHUNK = 16 * 1024 * 1024;

function post(msg, transfer) { self.postMessage(msg, transfer || []); }

async function readSlice(pos, len) {
  if (url) {
    var res = await fetch(url, { headers: { Range: "bytes=" + pos + "-" + (pos + len - 1) } });
    return new Uint8Array(await res.arrayBuffer());
  }
  return new Uint8Array(await file.slice(pos, pos + len).arrayBuffer());
}

function fileSize() {
  return file ? file.size : self.testSize;
}

function text(b, from, n) {
  var s = "";
  for (var i = from; i < from + n; i++) s += String.fromCharCode(b[i]);
  return s;
}

/* Loại file theo nội dung (không theo đuôi). */
async function detect() {
  var h = await readSlice(0, 0x210);
  var m = text(h, 0, 4);
  if (m === "RVZ\x01") return "rvz";
  if (m === "WIA\x01") return "wia";
  if (m === "WBFS") return "wbfs";
  if (m === "CISO") return "ciso";
  if (h[0] === 0x01 && h[1] === 0xC0 && h[2] === 0x0B && h[3] === 0xB1) return "gcz";
  if (text(h, 0x200, 4) === "NKIT") return "nkit";
  if (h[0x18] === 0x5D && h[0x19] === 0x1C && h[0x1A] === 0x9E && h[0x1B] === 0xA3) return "iso";   // magic đĩa Wii
  if (h[0x1C] === 0xC2 && h[0x1D] === 0x33 && h[0x1E] === 0x9F && h[0x1F] === 0x3D) return "gc";    // đĩa GameCube
  return "khac";
}

async function source() {
  var kind = await detect();
  if (kind === "rvz") {
    var r = new RvzReader(readSlice);
    var info = await r.open();
    if (!info.wii) return { kind: "gc" };
    return { kind: kind, gameId: info.gameId, discVersion: info.discVersion, size: info.isoSize,
             read: function (p, n) { return r.read(p, n); } };
  }
  if (kind === "iso") {
    var h = await readSlice(0, 8);
    return { kind: kind, gameId: text(h, 0, 6), discVersion: h[7], size: fileSize(), read: readSlice };
  }
  return { kind: kind };
}

async function check(expect) {
  var s = await source();
  if (!s.read) { post({ type: "checked", ok: false, kind: s.kind, reason: "format" }); return; }
  var base = { type: "checked", kind: s.kind, gameId: s.gameId, discVersion: s.discVersion };
  if (s.gameId !== expect.gameId) { post(Object.assign(base, { ok: false, reason: "game" })); return; }
  if (s.discVersion !== expect.discVersion) { post(Object.assign(base, { ok: false, reason: "rev" })); return; }
  if (s.size !== expect.srcSize) { post(Object.assign(base, { ok: false, reason: "size" })); return; }
  if (s.kind === "rvz") {
    // RVZ: kiểm tra toàn bộ sẽ mất gấp đôi thời gian; dữ liệu được kiểm từng cửa sổ (adler32) khi vá,
    // và ISO ra được so CRC32 lúc cuối
    post(Object.assign(base, { ok: true }));
    return;
  }
  var crc = 0, size = s.size;
  for (var pos = 0; pos < size; pos += CHUNK) {
    crc = crc32(await readSlice(pos, Math.min(CHUNK, size - pos)), crc);
    post({ type: "progress", phase: "check", done: Math.min(pos + CHUNK, size), total: size });
  }
  post(Object.assign(base, { ok: crc === expect.srcCrc32, reason: "crc", crc32: crc }));
}

async function patch(patchUrl, expect) {
  var s = await source();
  if (!s.read) throw new Error("định dạng file không hỗ trợ");
  var res = await fetch(patchUrl);
  if (!res.ok) throw new Error("không tải được bản vá (" + res.status + ")");
  var bytes = new Uint8Array(await res.arrayBuffer());
  var result = await vcdiffDecode(bytes, s.read, function (chunk) {
    return new Promise(function (resolve) {
      ackResolve = resolve;
      post({ type: "chunk", data: chunk }, [chunk.buffer]);
    });
  }, function (done) {
    post({ type: "progress", phase: "patch", done: done, total: expect.outSize });
  });
  post({ type: "done", size: result.size, crc32: result.crc32 });
}

self.onmessage = function (e) {
  var m = e.data;
  if (m.cmd === "ack") {
    var r = ackResolve;
    ackResolve = null;
    if (r) r();
    return;
  }
  file = m.file || null;
  url = m.url || null;
  self.testSize = m.size;
  var job = m.cmd === "check" ? check(m.expect) : patch(m.patchUrl, m.expect);
  job.catch(function (err) { post({ type: "error", message: err && err.message ? err.message : String(err) }); });
};
