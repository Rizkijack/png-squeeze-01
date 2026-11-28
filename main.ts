// png-squeeze-01 entry: a lossless PNG squeezer for 1280x720 RGBA screenshots.
//
// Reads every /input/<id>/image.png (a stored PNG, colour type 6) and writes
// /output/<id>/image.png, the same pixels in as few bytes as it can. For each
// image it tries the forms that hold it exactly -- a palette when it has at
// most 256 colours, grey / grey+alpha when every pixel is grey, RGB when it is
// opaque, RGBA otherwise, with a tRNS key when one transparent value covers
// every non-opaque pixel -- and, inside each form, the PNG filters that shrink
// it most: fixed filters, the minimum-sum choice per row, the
// fewest-distinct-pairs choice per row, and brute force (each row's trials
// weighed by deflating the row). Every choice is screened by its zlib stream
// at level 6; the winner is written at level 9, keeping the smallest of a few
// zlib settings, then an optimal-parsing deflate on the largest screened
// images. Everything is fixed work: no clock, no randomness, no
// environment input, so two runs write the same bytes.
//
// Node 22 runs this file directly (plain JavaScript in a .ts file). Only
// Node's built-in modules are used; nothing is installed.
import { deflateSync, inflateSync, constants as ZLIB } from 'node:zlib';
import { copyFileSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---------------------------------------------------------------- PNG codec

const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks) {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

// ---------------------------------------------------------------- PNG filters

function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

// Row `cur` (stride samples, bpp bytes a pixel, `prev` the row above or null)
// filtered by `type` into out[0, stride).
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) {
    out.set(cur);
  } else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) {
      out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
    }
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

// Sum of a filtered row's bytes read as signed (-128 to 127), absolute:
// the PNG specification's minimum-sum heuristic cost.
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

// How many distinct pairs of neighbouring bytes a filtered row holds.
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

// How many bytes written before a row brute force compresses its trials after.
const BRUTE_CONTEXT = 32768;
// The zlib level brute force weighs a row's trials at.
const BRUTE_LEVEL = 4;

// The raw data of an image of `samples` (height rows of width x bpp samples),
// each row behind its filter byte. `choice` is a filter type (0 to 4) for
// every row, or 'minsum' / 'pairs' / 'brute': each row the type with the
// least cost, the lower type on a tie. 'brute' weighs each trial by deflating
// the row at level 4 after the 32 KiB written before it; the others weigh by
// the row's own bytes alone.
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = [];
  for (let t = 0; t < 5; t++) {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    trial.push(row);
  }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else {
        cost = deflateSync(
          trial[t],
          before.length === 0
            ? { level: BRUTE_LEVEL, memLevel: 9 }
            : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before },
        ).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------------------------------------------------------------- PNG decode

// The image a stored PNG holds, as RGBA, or null when it does not read.
// Only what the contest's inputs hold is supported: bit depth 8, colour
// type 6, no interlace, one IDAT zlib stream.
function decodePng(bytes) {
  if (bytes.length < SIGNATURE.length) return null;
  for (let i = 0; i < SIGNATURE.length; i++) if (bytes[i] !== SIGNATURE[i]) return null;
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = SIGNATURE.length;
  let width = 0;
  let height = 0;
  let colourType = -1;
  const idat = [];
  while (at + 12 <= bytes.length) {
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (at + 12 + len > bytes.length) return null;
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      width = dv.getUint32(0);
      height = dv.getUint32(4);
      if (data[8] !== 8 || data[12] !== 0) return null;
      colourType = data[9];
    } else if (type === 'IDAT') {
      idat.push(data);
    } else if (type === 'IEND') {
      break;
    }
  }
  if (colourType !== 6 || width === 0 || height === 0 || idat.length === 0) return null;
  const stride = width * 4;
  const expected = height * (stride + 1);
  let raw;
  try {
    raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  } catch {
    return null;
  }
  if (raw.length !== expected) return null;
  // Unfilter in place, row by row.
  const rgba = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) return null;
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) {
      rgba.set(raw.subarray(src, src + stride), o);
    } else if (ft === 1) {
      for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (i >= 4 ? rgba[o + i - 4] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) rgba[o + i] = raw[src + i] + (y > 0 ? rgba[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) {
        rgba[o + i] = raw[src + i] + (((i >= 4 ? rgba[o + i - 4] : 0) + (y > 0 ? rgba[p + i] : 0)) >> 1);
      }
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= 4 ? rgba[o + i - 4] : 0;
        const b = y > 0 ? rgba[p + i] : 0;
        const c = y > 0 && i >= 4 ? rgba[p + i - 4] : 0;
        rgba[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------- image forms

// What the image holds: whether every pixel is opaque, whether every pixel
// is grey, and its colours when at most 256.
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = rgba.byteOffset % 4 === 0
    ? new Uint32Array(rgba.buffer, rgba.byteOffset, n)
    : new Uint32Array(rgba.slice().buffer, 0, n);
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else {
        counts.set(c, k + 1);
      }
    }
  }
  // A colour as [r, g, b, a] read back from the bytes, never from the word.
  const colours = many
    ? null
    : [...counts.keys()].map((c) => {
        const b = new Uint8Array(Uint32Array.of(c).buffer);
        return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
      });
  return { opaque, grey, colours };
}

// The one fully transparent value (grey or RGB) the image may key by tRNS
// instead of an alpha channel: every pixel opaque or that exact value at
// alpha 0, and no opaque pixel of the same value. Null when there is none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// The image's samples in colour type `ct` (0, 2, 4 or 6) from its RGBA.
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

// A palette's entries in the order a trial writes them: the transparent ones
// first (by alpha), then by `order` (count or luminance).
function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

// The palette form: {plte, trns, indices}.
function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = rgba.byteOffset % 4 === 0
    ? new Uint32Array(rgba.buffer, rgba.byteOffset, n)
    : new Uint32Array(rgba.slice().buffer, 0, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

// ---------------------------------------------------------------- optimal deflate
// A lean zopfli-style optimal-parsing DEFLATE (hash-chain matcher + forward
// DP optimal parse + iterative Huffman refinement + block splitting), written
// from scratch for this entry. It beats zlib level 9 by a few percent on the
// structured screenshots this contest scores, and it is only run where the
// screened size says there is enough to gain (see OPT_MIN_SCREEN below).
// It validates its own output by inflating it back; on any failure it
// returns null and the caller keeps the zlib stream. Deterministic: fixed
// work, no clock, no randomness.

// Optimal-parsing DEFLATE prototype (scratch). Lean zopfli-style:
// hash-chain matcher + forward DP optimal parse + iterative Huffman
// refinement + block splitting. Emits a zlib stream. Validated by inflate.
// ---------------------------------------------------------------- tables
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
// length code (257..285) and extra bits for a match length 3..258
const LEN_CODE = new Int32Array(259); // values 257..285 do NOT fit in Uint8!
const LEN_EXT = new Uint8Array(259);
for (let c = 0; c < 29; c++) {
  const base = LEN_BASE[c];
  const next = c === 28 ? 259 : LEN_BASE[c + 1];
  for (let l = base; l < next; l++) { LEN_CODE[l] = 257 + c; LEN_EXT[l] = LEN_EXTRA[c]; }
}
// distance code (0..29) and extra bits for a distance 1..32768
const DIST_CODE = new Uint8Array(32769);
const DIST_EXT = new Uint8Array(32769);
for (let c = 0; c < 30; c++) {
  const base = DIST_BASE[c];
  const next = c === 29 ? 32769 : DIST_BASE[c + 1];
  for (let d = base; d < next; d++) { DIST_CODE[d] = c; DIST_EXT[d] = DIST_EXTRA[c]; }
}
// fixed Huffman lengths
const FIXED_LIT_LEN = new Uint8Array(288);
for (let i = 0; i < 288; i++) FIXED_LIT_LEN[i] = i < 144 ? 8 : i < 256 ? 9 : i < 280 ? 7 : 8;
const FIXED_DIST_LEN = new Uint8Array(30).fill(5);

function adler32(bytes) {
  let a = 1, b = 0;
  for (let i = 0; i < bytes.length;) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) { a += bytes[i]; b += a; }
    a %= 65521; b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------- Huffman
// Build code lengths from frequencies, capped at maxLen (zlib's overflow fix).
function buildLengths(freq, maxLen) {
  const n = freq.length;
  const len = new Uint8Array(n);
  // heap of [freq, symbol]; leaves then internal nodes (symbol -1)
  const heap = [];
  const push = (f, s, d) => {
    heap.push([f, s, d]);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (heap[p][0] <= heap[i][0]) break;
      [heap[p], heap[i]] = [heap[i], heap[p]];
      i = p;
    }
  };
  const pop = () => {
    const top = heap[0];
    const last = heap.pop();
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1, r = l + 1;
        let m = i;
        if (l < heap.length && heap[l][0] < heap[m][0]) m = l;
        if (r < heap.length && heap[r][0] < heap[m][0]) m = r;
        if (m === i) break;
        [heap[m], heap[i]] = [heap[i], heap[m]];
        i = m;
      }
    }
    return top;
  };
  let count = 0;
  for (let s = 0; s < n; s++) if (freq[s] > 0) { push(freq[s], s, 0); count++; }
  if (count === 0) return len;
  if (count === 1) { len[heap[0][1]] = 1; return len; }
  // internal nodes get symbol -1 and depth = max child depth + 1; track via arrays
  const depth = new Int32Array(n);
  const alive = [];
  for (let s = 0; s < n; s++) if (freq[s] > 0) alive.push(s);
  // Simpler: build tree with explicit nodes.
  const nodes = alive.map((s) => ({ f: freq[s], sym: s, left: null, right: null }));
  nodes.sort((a, b) => a.f - b.f);
  const queue = [...nodes];
  while (queue.length > 1) {
    const a = queue.shift();
    const b = queue.shift();
    const node = { f: a.f + b.f, sym: -1, left: a, right: b };
    // insert sorted
    let i = 0;
    while (i < queue.length && queue[i].f < node.f) i++;
    queue.splice(i, 0, node);
  }
  const walk = (node, d) => {
    if (node.sym >= 0) { len[node.sym] = d; return; }
    walk(node.left, d + 1);
    walk(node.right, d + 1);
  };
  walk(queue[0], 0);
  // length limiting (zlib's overflow redistribution)
  const blCount = new Int32Array(maxLen + 1);
  let overflow = 0;
  for (let s = 0; s < n; s++) {
    if (len[s] === 0) continue;
    if (len[s] > maxLen) { overflow++; len[s] = maxLen; }
    blCount[len[s]]++;
  }
  if (overflow > 0) {
    // Each redistribution step reduces the Kraft sum by exactly 2^-maxLen.
    // The zlib-style loop runs overflow/2 times, which is only enough when
    // every overflowed leaf sat at depth maxLen+1; leaves deeper than that
    // leave the code oversubscribed (Kraft > 1, "invalid code lengths set").
    // So run it exactly (Kraft-1)*2^maxLen times instead.
    let units = 0;
    for (let s = 0; s < n; s++) if (len[s] > 0) units += 1 << (maxLen - len[s]);
    let excess = units - (1 << maxLen);
    while (excess > 0) {
      let bits = maxLen - 1;
      while (blCount[bits] === 0) bits--;
      blCount[bits]--;
      blCount[bits + 1] += 2;
      blCount[maxLen]--;
      excess--;
    }
    // reassign lengths by frequency order
    const order = [];
    for (let s = 0; s < n; s++) if (freq[s] > 0) order.push(s);
    order.sort((a, b) => freq[b] - freq[a] || a - b);
    let idx = 0;
    for (let bits = 1; bits <= maxLen; bits++) {
      for (let k = 0; k < blCount[bits]; k++) len[order[idx++]] = bits;
    }
  }
  return len;
}

// Canonical codes from lengths: returns Int32Array of codes (bit-reversed for LSB-first writing).
function canonicalCodes(len) {
  const n = len.length;
  const blCount = new Int32Array(16);
  for (let s = 0; s < n; s++) if (len[s] > 0) blCount[len[s]]++;
  const next = new Int32Array(16);
  let code = 0;
  for (let bits = 1; bits < 16; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    next[bits] = code;
  }
  const codes = new Int32Array(n);
  for (let s = 0; s < n; s++) {
    if (len[s] === 0) continue;
    codes[s] = next[len[s]]++;
  }
  return codes;
}

function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) { r = (r << 1) | (code & 1); code >>>= 1; }
  return r;
}

// ---------------------------------------------------------------- bit writer
class BitWriter {
  constructor(capacity) {
    this.buf = new Uint8Array(capacity);
    this.pos = 0; // byte position
    this.bit = 0; // bits used in current byte
  }
  writeBits(value, count) {
    for (let i = 0; i < count; i++) {
      if (value & (1 << i)) this.buf[this.pos] |= 1 << this.bit;
      if (++this.bit === 8) { this.bit = 0; this.pos++; }
    }
  }
  writeCode(code, len) {
    // Huffman codes are emitted MSB-first; the stream packs LSB-first.
    this.writeBits(reverseBits(code, len), len);
  }
  align() {
    if (this.bit !== 0) { this.bit = 0; this.pos++; }
  }
  bytes() {
    return this.buf.subarray(0, this.pos + (this.bit > 0 ? 1 : 0));
  }
}

// ---------------------------------------------------------------- matcher + DP
const HASH_SIZE = 65536; // 2^16 buckets; multiplicative hash spreads well
const MAX_CHAIN = 128;
const NICE_LEN = 128;
const GOOD_LEN = 32;
const MAX_DIST = 32768;

// Module-level reusable buffers (grown as needed).
let BUF_N = 0;
let headBuf, prevBuf, costBuf, prevLenBuf, prevDistBuf, sublenBuf, sublenMarkBuf;
function ensureBufs(n) {
  if (n <= BUF_N) return;
  BUF_N = n;
  headBuf = new Int32Array(HASH_SIZE);
  prevBuf = new Int32Array(n);
  costBuf = new Int32Array(n + 1);
  prevLenBuf = new Uint16Array(n + 1);
  prevDistBuf = new Int32Array(n + 1);
  sublenBuf = new Int32Array(259);
  sublenMarkBuf = new Int32Array(259);
}

function hashAt(data, i) {
  // 3-byte multiplicative hash (top 16 bits). Reverted from 4-byte: the
  // 4-byte hash missed length-3 matches and hurt i002, with no speed win.
  const v = (data[i] << 16) | (data[i + 1] << 8) | data[i + 2];
  return (Math.imul(v, 2654435761) >>> 16) & (HASH_SIZE - 1);
}

// Find matches at position i. Fills sublen[3..L] (min distance per length),
// returns the longest length. `mark` stamps this position's sublen entries.
function findMatches(data, n, i, head, prev, sublen, sublenMark, mark, chainDepth = MAX_CHAIN) {
  let best = 0;
  let minD = 1 << 30;
  const maxL = Math.min(258, n - i);
  // Fast path: a run of identical bytes gives a dist=1 match (the cheapest
  // distance). If the run is long it dominates, so skip the chain walk.
  if (i > 0 && data[i] === data[i - 1]) {
    let l = 0;
    while (l < maxL && data[i + l] === data[i - 1 + l]) l++;
    if (l >= 3) {
      for (let k = 3; k <= l; k++) { sublen[k] = 1; sublenMark[k] = mark; }
      best = l; minD = 1;
      if (l >= GOOD_LEN) return l;
    }
  }
  let cur = head[hashAt(data, i)];
  let chain = chainDepth;
  while (cur !== -1 && chain-- > 0) {
    const dist = i - cur;
    if (dist > MAX_DIST) break;
    let l = 0;
    while (l < maxL && data[cur + l] === data[i + l]) l++;
    if (l >= 3) {
      // Only a new longest or a new closest distance can improve the frontier.
      if (l > best || dist < minD) {
        for (let k = 3; k <= l; k++) {
          if (sublenMark[k] !== mark || dist < sublen[k]) { sublen[k] = dist; sublenMark[k] = mark; }
        }
      }
      if (dist < minD) minD = dist;
      if (l > best) {
        best = l;
        if (l >= NICE_LEN) break;
      }
    }
    cur = prev[cur];
    if (best >= GOOD_LEN) chain = Math.min(chain, chainDepth >> 2);
  }
  return best;
}

// One optimal-parse pass over `data` with the given Huffman lengths.
// Returns { cost, prevLen, prevDist } (buffers reused; copy before next pass).
function optimalParse(data, litLen, distLen, chainDepth = MAX_CHAIN) {
  const n = data.length;
  ensureBufs(n);
  const head = headBuf, prev = prevBuf, cost = costBuf;
  const prevLen = prevLenBuf, prevDist = prevDistBuf;
  const sublen = sublenBuf, sublenMark = sublenMarkBuf;
  head.fill(-1);
  sublenMark.fill(0);
  const INF = 1 << 30;
  cost.fill(INF);
  cost[0] = 0;
  // cost of each match length / distance under the current lengths
  const lenCost = new Int32Array(259);
  for (let l = 3; l <= 258; l++) lenCost[l] = litLen[LEN_CODE[l]] + LEN_EXT[l];
  const distCost = new Int32Array(MAX_DIST + 1);
  for (let d = 1; d <= MAX_DIST; d++) distCost[d] = distLen[DIST_CODE[d]] + DIST_EXT[d];
  let mark = 1;
  for (let i = 0; i < n; i++) {
    const ci = cost[i];
    // literal
    const litC = ci + litLen[data[i]];
    if (litC < cost[i + 1]) { cost[i + 1] = litC; prevLen[i + 1] = 0; prevDist[i + 1] = 0; }
    if (i + 2 < n) {
      const L = findMatches(data, n, i, head, prev, sublen, sublenMark, mark++, chainDepth);
      if (L >= 3) {
        // Pareto frontier: per distance segment, its min and max length.
        let segD = sublen[3];
        let segStart = 3;
        for (let l = 4; l <= L; l++) {
          const d = sublenMark[l] === mark - 1 ? sublen[l] : 0;
          if (d !== segD) {
            relax(i, segStart, segD);
            relax(i, l - 1, segD);
            segD = d;
            segStart = l;
          }
        }
        relax(i, L, segD);
        relax(i, segStart, segD);
      }
    }
    const h = hashAt(data, i);
    prev[i] = head[h];
    head[h] = i;
  }
  function relax(i, len, dist) {
    if (len < 3 || dist <= 0) return;
    const nc = cost[i] + lenCost[len] + distCost[dist];
    const j = i + len;
    if (nc < cost[j]) { cost[j] = nc; prevLen[j] = len; prevDist[j] = dist; }
  }
  return { cost: cost[n], prevLen, prevDist };
}

// Walk the parse back from n into flat symbol arrays (forward order).
// Returns { count, match:Uint8Array, val:Uint16Array, dist:Int32Array, pos:Int32Array }.
function extractSymbols(data, prevLen, prevDist) {
  const n = data.length;
  // First pass: count symbols (walk back).
  let count = 0;
  for (let j = n; j > 0;) {
    count++;
    j -= prevLen[j] === 0 ? 1 : prevLen[j];
  }
  const match = new Uint8Array(count);
  const val = new Uint16Array(count);
  const dist = new Int32Array(count);
  const pos = new Int32Array(count);
  let idx = count;
  for (let j = n; j > 0;) {
    const len = prevLen[j];
    idx--;
    if (len === 0) {
      match[idx] = 0;
      val[idx] = data[j - 1];
      dist[idx] = 0;
      pos[idx] = j - 1;
      j -= 1;
    } else {
      match[idx] = 1;
      val[idx] = len;
      dist[idx] = prevDist[j];
      pos[idx] = j - len;
      j -= len;
    }
  }
  return { count, match, val, dist, pos };
}

function countFreqs(syms, i0 = 0, i1 = syms.count) {
  const lit = new Int32Array(288);
  const dist = new Int32Array(30);
  for (let i = i0; i < i1; i++) {
    if (syms.match[i]) {
      lit[LEN_CODE[syms.val[i]]]++;
      dist[DIST_CODE[syms.dist[i]]]++;
    } else lit[syms.val[i]]++;
  }
  lit[256]++; // end of block
  return { lit, dist };
}

// ---------------------------------------------------------------- dynamic header
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

function buildDynamicHeader(litLen, distLen) {
  let hlit = 257;
  for (let i = 287; i >= 257; i--) if (litLen[i] > 0) { hlit = i + 1; break; }
  let hdist = 1;
  for (let i = 29; i >= 1; i--) if (distLen[i] > 0) { hdist = i + 1; break; }
  const lens = [];
  for (let i = 0; i < hlit; i++) lens.push(litLen[i]);
  for (let i = 0; i < hdist; i++) lens.push(distLen[i]);
  const rleSym = [], rleExtra = [];
  let i = 0;
  while (i < lens.length) {
    const v = lens[i];
    let run = 1;
    while (i + run < lens.length && lens[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 3) {
        if (r >= 11) { const take = Math.min(r, 138); rleSym.push(18); rleExtra.push(take - 11); r -= take; }
        else { rleSym.push(17); rleExtra.push(r - 3); r = 0; }
      }
      while (r-- > 0) { rleSym.push(0); rleExtra.push(0); }
    } else {
      rleSym.push(v); rleExtra.push(0);
      let r = run - 1;
      while (r >= 3) { const take = Math.min(r, 6); rleSym.push(16); rleExtra.push(take - 3); r -= take; }
      while (r-- > 0) { rleSym.push(v); rleExtra.push(0); }
    }
    i += run;
  }
  const clFreq = new Int32Array(19);
  for (const s of rleSym) clFreq[s]++;
  const clLen = buildLengths(clFreq, 7);
  let hclen = 4;
  for (let k = 18; k >= 4; k--) if (clLen[CL_ORDER[k]] > 0) { hclen = k + 1; break; }
  let bits = 14 + 3 * hclen;
  for (let k = 0; k < rleSym.length; k++) {
    bits += clLen[rleSym[k]];
    if (rleSym[k] === 16) bits += 2;
    else if (rleSym[k] === 17) bits += 3;
    else if (rleSym[k] === 18) bits += 7;
  }
  return { hlit, hdist, hclen, clLen, clCode: canonicalCodes(clLen), rleSym, rleExtra, bits };
}

// Cheapest encoding of one block of symbols: dynamic or fixed Huffman.
function blockCost(syms, i0, i1) {
  const { lit, dist } = countFreqs(syms, i0, i1);
  let distinctLit = 0, matches = 0;
  for (let s = 0; s < 288; s++) if (lit[s] > 0) distinctLit++;
  for (let s = 0; s < 30; s++) matches += dist[s];
  let fixedBits = 3 + FIXED_LIT_LEN[256];
  for (let i = i0; i < i1; i++) {
    if (syms.match[i]) fixedBits += FIXED_LIT_LEN[LEN_CODE[syms.val[i]]] + LEN_EXT[syms.val[i]] + FIXED_DIST_LEN[DIST_CODE[syms.dist[i]]] + DIST_EXT[syms.dist[i]];
    else fixedBits += FIXED_LIT_LEN[syms.val[i]];
  }
  if (matches === 0 || distinctLit < 2) return { type: 'fixed', bits: fixedBits };
  const litLen = buildLengths(lit, 15);
  const distLen = buildLengths(dist, 15);
  const hdr = buildDynamicHeader(litLen, distLen);
  let dynBits = 3 + hdr.bits + litLen[256];
  for (let i = i0; i < i1; i++) {
    if (syms.match[i]) dynBits += litLen[LEN_CODE[syms.val[i]]] + LEN_EXT[syms.val[i]] + distLen[DIST_CODE[syms.dist[i]]] + DIST_EXT[syms.dist[i]];
    else dynBits += litLen[syms.val[i]];
  }
  if (dynBits <= fixedBits) return { type: 'dynamic', bits: dynBits, litLen, distLen, hdr };
  return { type: 'fixed', bits: fixedBits };
}

function candidateSplits(syms, rowLen) {
  const count = syms.count;
  const dedupe = (cuts) => [...new Set(cuts)].sort((a, b) => a - b);
  const cands = [dedupe([0, count])];
  for (const k of [2, 4, 8]) {
    const cuts = [0];
    for (let i = 1; i < k; i++) cuts.push(Math.floor(count * i / k));
    cuts.push(count);
    cands.push(dedupe(cuts));
  }
  if (rowLen > 0) {
    for (const rows of [90, 180, 360]) {
      const cuts = [0];
      let nextRow = rows;
      for (let i = 0; i < count; i++) {
        if (Math.floor(syms.pos[i] / rowLen) >= nextRow) { cuts.push(i); nextRow += rows; }
      }
      cuts.push(count);
      const d = dedupe(cuts);
      if (d.length > 2) cands.push(d);
    }
  }
  return cands;
}

function emitData(bw, syms, i0, i1, litLen, litCode, distLen, distCode) {
  for (let i = i0; i < i1; i++) {
    if (syms.match[i]) {
      const l = syms.val[i];
      const lc = LEN_CODE[l];
      bw.writeCode(litCode[lc], litLen[lc]);
      if (LEN_EXT[l] > 0) bw.writeBits(l - LEN_BASE[LEN_CODE[l] - 257], LEN_EXT[l]);
      const d = syms.dist[i];
      const dc = DIST_CODE[d];
      bw.writeCode(distCode[dc], distLen[dc]);
      if (DIST_EXT[d] > 0) bw.writeBits(d - DIST_BASE[dc], DIST_EXT[d]);
    } else {
      const v = syms.val[i];
      bw.writeCode(litCode[v], litLen[v]);
    }
  }
  bw.writeCode(litCode[256], litLen[256]);
}

function emitBlock(bw, syms, i0, i1, isLast, info) {
  if (info.type === 'fixed') {
    bw.writeBits(isLast ? 1 : 0, 1);
    bw.writeBits(1, 2);
    emitData(bw, syms, i0, i1, FIXED_LIT_LEN, canonicalCodes(FIXED_LIT_LEN), FIXED_DIST_LEN, canonicalCodes(FIXED_DIST_LEN));
  } else {
    bw.writeBits(isLast ? 1 : 0, 1);
    bw.writeBits(2, 2);
    const { litLen, distLen, hdr } = info;
    bw.writeBits(hdr.hlit - 257, 5);
    bw.writeBits(hdr.hdist - 1, 5);
    bw.writeBits(hdr.hclen - 4, 4);
    for (let k = 0; k < hdr.hclen; k++) bw.writeBits(hdr.clLen[CL_ORDER[k]], 3);
    for (let k = 0; k < hdr.rleSym.length; k++) {
      const s = hdr.rleSym[k];
      bw.writeCode(hdr.clCode[s], hdr.clLen[s]);
      if (s === 16) bw.writeBits(hdr.rleExtra[k], 2);
      else if (s === 17) bw.writeBits(hdr.rleExtra[k], 3);
      else if (s === 18) bw.writeBits(hdr.rleExtra[k], 7);
    }
    emitData(bw, syms, i0, i1, litLen, canonicalCodes(litLen), distLen, canonicalCodes(distLen));
  }
}

// The optimal-parsing zlib stream of `data`, or null when it fails validation.
// opts: iterations (DP passes, default 2), chain, rowLen (bytes a row).
function optDeflate(data, opts = {}) {
  const iterations = opts.iterations ?? 2;
  const chainDepth = opts.chain ?? MAX_CHAIN;
  const chainDepth2 = opts.chain2 ?? chainDepth; // later passes can use a shallower chain
  const rowLen = opts.rowLen || 0;
  let litLen = FIXED_LIT_LEN, distLen = FIXED_DIST_LEN;
  let syms = null;
  for (let it = 0; it < iterations; it++) {
    const { prevLen, prevDist } = optimalParse(data, litLen, distLen, it === 0 ? chainDepth : chainDepth2);
    syms = extractSymbols(data, prevLen, prevDist);
    const { lit, dist } = countFreqs(syms);
    litLen = buildLengths(lit, 15);
    distLen = buildLengths(dist, 15);
  }
  let best = null;
  for (const cuts of candidateSplits(syms, rowLen)) {
    let bits = 0;
    const infos = [];
    for (let b = 0; b + 1 < cuts.length; b++) {
      const info = blockCost(syms, cuts[b], cuts[b + 1]);
      infos.push(info);
      bits += info.bits;
    }
    if (best === null || bits < best.bits) best = { bits, cuts, infos };
  }
  const bw = new BitWriter(Math.ceil(best.bits / 8) + 32);
  for (let b = 0; b + 1 < best.cuts.length; b++) {
    emitBlock(bw, syms, best.cuts[b], best.cuts[b + 1], b + 2 === best.cuts.length, best.infos[b]);
  }
  const deflate = bw.bytes();
  const out = new Uint8Array(2 + deflate.length + 4);
  out[0] = 0x78;
  out[1] = 0x9c;
  out.set(deflate, 2);
  new DataView(out.buffer).setUint32(2 + deflate.length, adler32(data));
  // Validate: it must inflate back to exactly the input.
  try {
    const back = inflateSync(out);
    if (back.length !== data.length) { return null; }
    for (let i = 0; i < data.length; i++) if (back[i] !== data[i]) { return null; }
  } catch {
    return null;
  }
  return out;
}

// ---------------------------------------------------------------- encode one

// The bytes a form's PLTE and tRNS chunks take in its file (12 bytes of
// length, type and CRC around each chunk's data).
const chunkBytes = (form) =>
  (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

// The PNG of an image of `form` whose IDAT holds the zlib stream `idat`.
function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// Deflate `raw` at level 9 and keep the smallest stream: memLevel 9 and 8
// with the default strategy, and, for rows whose filter was chosen per row
// ('minsum' or 'pairs'), memLevel 8 with the filtered strategy too. Fixed
// work, no clock.
function bestDeflate(raw, choice) {
  let best = deflateSync(raw, { level: 9, memLevel: 9 });
  const m8 = deflateSync(raw, { level: 9, memLevel: 8 });
  if (m8.length < best.length) best = m8;
  if (choice === 'minsum' || choice === 'pairs') {
    const filt = deflateSync(raw, { level: 9, memLevel: 8, strategy: ZLIB.Z_FILTERED });
    if (filt.length < best.length) best = filt;
  }
  return best;
}

// The forms an image can take, each {colourType, bpp, samples, plte, trns,
// filters}: a palette when it has at most 256 colours, else (or also, when
// it is grey) the channel form its pixels allow.
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [
      ['count', [0, 'minsum']],
      ['luminance', [0, 'minsum', 'brute']],
    ]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({
    colourType: ct,
    bpp,
    samples: samplesOf(rgba, ct),
    plte: null,
    trns,
    filters: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'],
  });
  return forms;
}

// The optimal deflate is only worth its seconds where the screened stream is
// large: on the practice set it gains ~5-6% on the big images and ~0% or
// worse on the small ones. Cap the runs so the whole set stays far inside
// the 60 s wall even if a fresh set screens larger.
const OPT_MIN_SCREEN = 100000;
const OPT_MAX_RUNS = 3;
let optRuns = 0;

// The zlib setting every choice is screened by.
const SCREEN = { level: 6, memLevel: 8, strategy: ZLIB.Z_DEFAULT_STRATEGY };

// The smallest lossless PNG of one image: every form's every filter choice
// screened by its zlib stream at level 6; the best form's winner written at
// level 9, keeping the smallest of a few zlib settings.
function encodePng(rgba, width, height) {
  let best = null;
  for (const form of formsOf(rgba)) {
    const overhead = 8 + 25 + chunkBytes(form) + 12 + 12;
    let bestRaw = null;
    let bestChoice = 0;
    let bestScreen = Infinity;
    for (const choice of form.filters) {
      const raw = filtered(form.samples, width, height, form.bpp, choice);
      const screenBytes = deflateSync(raw, SCREEN).length;
      if (screenBytes < bestScreen) {
        bestScreen = screenBytes;
        bestRaw = raw;
        bestChoice = choice;
      }
    }
    const bytes = overhead + bestScreen;
    if (best === null || bytes < best.bytes) {
      best = { form, raw: bestRaw, choice: bestChoice, bytes, screen: bestScreen };
    }
  }
  let idat = bestDeflate(best.raw, best.choice);
  // Optimal-parse the winner where the screened size says it pays, keeping
  // whichever stream is smaller. The row length is the filtered stride.
  if (best.screen > OPT_MIN_SCREEN && optRuns < OPT_MAX_RUNS) {
    optRuns++;
    const opt = optDeflate(best.raw, { iterations: 2, chain: 128, rowLen: width * best.form.bpp + 1 });
    if (opt !== null && opt.length < idat.length) idat = opt;
  }
  return pngOfForm(width, height, best.form, idat);
}

// ---------------------------------------------------------------- run the set

for (const id of readdirSync(INPUT_DIR).sort()) {
  const inPath = join(INPUT_DIR, id, 'image.png');
  const outDir = join(OUTPUT_DIR, id);
  mkdirSync(outDir, { recursive: true });
  const outPath = join(outDir, 'image.png');
  try {
    const decoded = decodePng(new Uint8Array(readFileSync(inPath)));
    if (decoded === null) throw new Error('unreadable input');
    writeFileSync(outPath, encodePng(decoded.rgba, decoded.width, decoded.height));
  } catch {
    // Never leave an instance unanswered: the stored input is itself a
    // valid PNG of the same image, at 0 points but answered.
    copyFileSync(inPath, outPath);
  }
}
