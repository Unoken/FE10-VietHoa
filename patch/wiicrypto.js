/* SHA-1 và AES-128-CBC (chỉ mã hóa) bằng JS thuần, cho trình vá web đĩa Wii.
 * SHA-1 viết tay vì cây hash Wii cần hàng triệu lần băm khối 1 KB: gọi crypto.subtle.digest (bất đồng bộ)
 * cho từng khối chậm hơn nhiều. AES ở đây là bản dự phòng: trình duyệt có crypto.subtle (trang https) thì
 * wii.js dùng WebCrypto (tăng tốc phần cứng); bản thử và trang không bảo mật mới dùng AES này.
 */
"use strict";

/* ---- SHA-1 ---- */
var SHA1_W = new Int32Array(80);
var SHA1_H = new Int32Array(5);
var SHA1_TAIL = new Uint8Array(128);

function sha1Block(b, p) {
  var W = SHA1_W, H = SHA1_H, t, x;
  for (t = 0; t < 16; t++, p += 4) W[t] = (b[p] << 24) | (b[p + 1] << 16) | (b[p + 2] << 8) | b[p + 3];
  for (t = 16; t < 80; t++) { x = W[t - 3] ^ W[t - 8] ^ W[t - 14] ^ W[t - 16]; W[t] = (x << 1) | (x >>> 31); }
  var a = H[0], bb = H[1], c = H[2], d = H[3], e = H[4], tmp;
  for (t = 0; t < 20; t++) {
    tmp = (((a << 5) | (a >>> 27)) + ((bb & c) | (~bb & d)) + e + 0x5A827999 + W[t]) | 0;
    e = d; d = c; c = (bb << 30) | (bb >>> 2); bb = a; a = tmp;
  }
  for (; t < 40; t++) {
    tmp = (((a << 5) | (a >>> 27)) + (bb ^ c ^ d) + e + 0x6ED9EBA1 + W[t]) | 0;
    e = d; d = c; c = (bb << 30) | (bb >>> 2); bb = a; a = tmp;
  }
  for (; t < 60; t++) {
    tmp = (((a << 5) | (a >>> 27)) + ((bb & c) | (bb & d) | (c & d)) + e + 0x8F1BBCDC + W[t]) | 0;
    e = d; d = c; c = (bb << 30) | (bb >>> 2); bb = a; a = tmp;
  }
  for (; t < 80; t++) {
    tmp = (((a << 5) | (a >>> 27)) + (bb ^ c ^ d) + e + 0xCA62C1D6 + W[t]) | 0;
    e = d; d = c; c = (bb << 30) | (bb >>> 2); bb = a; a = tmp;
  }
  H[0] = (H[0] + a) | 0; H[1] = (H[1] + bb) | 0; H[2] = (H[2] + c) | 0; H[3] = (H[3] + d) | 0; H[4] = (H[4] + e) | 0;
}

/* SHA-1 của buf[off, off+len) ghi 20 byte vào out[outOff…]. */
function sha1Into(buf, off, len, out, outOff) {
  var H = SHA1_H, p, i;
  H[0] = 0x67452301; H[1] = 0xEFCDAB89 | 0; H[2] = 0x98BADCFE | 0; H[3] = 0x10325476; H[4] = 0xC3D2E1F0 | 0;
  var full = off + (len & ~63);
  for (p = off; p < full; p += 64) sha1Block(buf, p);
  var rem = len & 63, T = SHA1_TAIL;
  T.fill(0);
  for (i = 0; i < rem; i++) T[i] = buf[full + i];
  T[rem] = 0x80;
  var n = rem < 56 ? 64 : 128, bits = len * 8;
  var hi = Math.floor(bits / 4294967296), lo = bits >>> 0;
  T[n - 8] = hi >>> 24; T[n - 7] = hi >>> 16; T[n - 6] = hi >>> 8; T[n - 5] = hi;
  T[n - 4] = lo >>> 24; T[n - 3] = lo >>> 16; T[n - 2] = lo >>> 8; T[n - 1] = lo;
  sha1Block(T, 0);
  if (n === 128) sha1Block(T, 64);
  for (i = 0; i < 5; i++) {
    var h = H[i];
    out[outOff + i * 4] = h >>> 24; out[outOff + i * 4 + 1] = h >>> 16;
    out[outOff + i * 4 + 2] = h >>> 8; out[outOff + i * 4 + 3] = h;
  }
}

/* ---- AES-128 (mã hóa), bảng T ---- */
var AES_S = new Uint8Array(256), AES_T0 = new Int32Array(256), AES_T1 = new Int32Array(256),
    AES_T2 = new Int32Array(256), AES_T3 = new Int32Array(256);
(function () {
  var p = 1, q = 1, x;
  function rotl8(v, s) { return ((v << s) | (v >>> (8 - s))) & 0xFF; }
  do {
    p = (p ^ (p << 1) ^ (p & 0x80 ? 0x1B : 0)) & 0xFF;            // p × 3
    q = (q ^ (q << 1)) & 0xFF; q = (q ^ (q << 2)) & 0xFF; q = (q ^ (q << 4)) & 0xFF;
    if (q & 0x80) q ^= 0x09;                                       // q ÷ 3
    x = q ^ rotl8(q, 1) ^ rotl8(q, 2) ^ rotl8(q, 3) ^ rotl8(q, 4);
    AES_S[p] = (x ^ 0x63) & 0xFF;
  } while (p !== 1);
  AES_S[0] = 0x63;
  for (var i = 0; i < 256; i++) {
    var s = AES_S[i], s2 = ((s << 1) ^ (s & 0x80 ? 0x1B : 0)) & 0xFF, s3 = s2 ^ s;
    var t = (s2 << 24) | (s << 16) | (s << 8) | s3;
    AES_T0[i] = t;
    AES_T1[i] = (t >>> 8) | (t << 24);
    AES_T2[i] = (t >>> 16) | (t << 16);
    AES_T3[i] = (t >>> 24) | (t << 8);
  }
})();

/* Khóa 16 byte -> 44 từ khóa vòng. */
function aesExpandKey(key) {
  var rk = new Int32Array(44), i, t, rcon = 1;
  for (i = 0; i < 4; i++) rk[i] = (key[i * 4] << 24) | (key[i * 4 + 1] << 16) | (key[i * 4 + 2] << 8) | key[i * 4 + 3];
  for (i = 4; i < 44; i++) {
    t = rk[i - 1];
    if ((i & 3) === 0) {
      t = (t << 8) | (t >>> 24);
      t = (AES_S[t >>> 24] << 24) | (AES_S[(t >>> 16) & 255] << 16) | (AES_S[(t >>> 8) & 255] << 8) | AES_S[t & 255];
      t ^= rcon << 24;
      rcon = ((rcon << 1) ^ (rcon & 0x80 ? 0x1B : 0)) & 0xFF;
    }
    rk[i] = rk[i - 4] ^ t;
  }
  return rk;
}

/* AES-128-CBC: mã hóa src[srcOff, srcOff+len) (len chia hết cho 16) vào dst[dstOff…], IV 16 byte, không đệm. */
function aesCbcEncrypt(rk, iv, src, srcOff, len, dst, dstOff) {
  var S = AES_S, T0 = AES_T0, T1 = AES_T1, T2 = AES_T2, T3 = AES_T3;
  var c0 = (iv[0] << 24) | (iv[1] << 16) | (iv[2] << 8) | iv[3],
      c1 = (iv[4] << 24) | (iv[5] << 16) | (iv[6] << 8) | iv[7],
      c2 = (iv[8] << 24) | (iv[9] << 16) | (iv[10] << 8) | iv[11],
      c3 = (iv[12] << 24) | (iv[13] << 16) | (iv[14] << 8) | iv[15];
  for (var n = 0; n < len; n += 16) {
    var p = srcOff + n;
    var s0 = ((src[p] << 24) | (src[p + 1] << 16) | (src[p + 2] << 8) | src[p + 3]) ^ c0 ^ rk[0],
        s1 = ((src[p + 4] << 24) | (src[p + 5] << 16) | (src[p + 6] << 8) | src[p + 7]) ^ c1 ^ rk[1],
        s2 = ((src[p + 8] << 24) | (src[p + 9] << 16) | (src[p + 10] << 8) | src[p + 11]) ^ c2 ^ rk[2],
        s3 = ((src[p + 12] << 24) | (src[p + 13] << 16) | (src[p + 14] << 8) | src[p + 15]) ^ c3 ^ rk[3];
    var t0, t1, t2, t3, k = 4;
    for (var r = 1; r < 10; r++, k += 4) {
      t0 = T0[s0 >>> 24] ^ T1[(s1 >>> 16) & 255] ^ T2[(s2 >>> 8) & 255] ^ T3[s3 & 255] ^ rk[k];
      t1 = T0[s1 >>> 24] ^ T1[(s2 >>> 16) & 255] ^ T2[(s3 >>> 8) & 255] ^ T3[s0 & 255] ^ rk[k + 1];
      t2 = T0[s2 >>> 24] ^ T1[(s3 >>> 16) & 255] ^ T2[(s0 >>> 8) & 255] ^ T3[s1 & 255] ^ rk[k + 2];
      t3 = T0[s3 >>> 24] ^ T1[(s0 >>> 16) & 255] ^ T2[(s1 >>> 8) & 255] ^ T3[s2 & 255] ^ rk[k + 3];
      s0 = t0; s1 = t1; s2 = t2; s3 = t3;
    }
    c0 = ((S[s0 >>> 24] << 24) | (S[(s1 >>> 16) & 255] << 16) | (S[(s2 >>> 8) & 255] << 8) | S[s3 & 255]) ^ rk[40];
    c1 = ((S[s1 >>> 24] << 24) | (S[(s2 >>> 16) & 255] << 16) | (S[(s3 >>> 8) & 255] << 8) | S[s0 & 255]) ^ rk[41];
    c2 = ((S[s2 >>> 24] << 24) | (S[(s3 >>> 16) & 255] << 16) | (S[(s0 >>> 8) & 255] << 8) | S[s1 & 255]) ^ rk[42];
    c3 = ((S[s3 >>> 24] << 24) | (S[(s0 >>> 16) & 255] << 16) | (S[(s1 >>> 8) & 255] << 8) | S[s2 & 255]) ^ rk[43];
    var q = dstOff + n;
    dst[q] = c0 >>> 24; dst[q + 1] = c0 >>> 16; dst[q + 2] = c0 >>> 8; dst[q + 3] = c0;
    dst[q + 4] = c1 >>> 24; dst[q + 5] = c1 >>> 16; dst[q + 6] = c1 >>> 8; dst[q + 7] = c1;
    dst[q + 8] = c2 >>> 24; dst[q + 9] = c2 >>> 16; dst[q + 10] = c2 >>> 8; dst[q + 11] = c2;
    dst[q + 12] = c3 >>> 24; dst[q + 13] = c3 >>> 16; dst[q + 14] = c3 >>> 8; dst[q + 15] = c3;
  }
}
