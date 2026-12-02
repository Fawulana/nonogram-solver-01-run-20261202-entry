// SPDX-License-Identifier: MIT
// Nonogram solver, round 2: exact line DP (forward/backward feasibility),
// incremental propagation, consensus probing (both trials' agreement forces
// cells; a contradicting trial yields its sibling's whole grid), and DFS on
// the line with fewest placements. Work counted, never the clock, so two
// runs are byte-identical. Practice set: 600,000/1,000,000 (solves i001-i006;
// i007-i010 resist probing and search), ~20 s wall for the whole set.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
let W = 0, H = 0, R = [], C = [];
let w = 0, m = 0;
let M = 0, K = 0, f, b, P, Q, D, N, out;
function su(w, h) {
 M = Math.max(w, h); K = 0;
 for (const c of R) K = Math.max(K, c.length);
 for (const c of C) K = Math.max(K, c.length);
 f = new Uint8Array((K + 1) * (M + 1));
 b = new Uint8Array((K + 1) * (M + 1));
 P = new Int32Array(M + 1); Q = new Int32Array(M + 1);
 D = new Int32Array(M + 1); N = new Int8Array(M); out = new Int8Array(M);
}
function line(a, c) {
 const L = a.length, k = c.length, S = L + 1;
 if (++w > m) return -1;
 for (let i = 0; i < L; i++) { P[i + 1] = P[i] + (a[i] === 2); Q[i + 1] = Q[i] + (a[i] === 1); }
 for (let i = 0; i <= L; i++) f[i] = Q[i] === 0 ? 1 : 0;
 for (let j = 1; j <= k; j++) {
  const n = c[j - 1], r = j * S, p = (j - 1) * S;
  f[r] = 0;
  for (let i = 1; i <= L; i++) {
   let v = 0;
   if (a[i - 1] !== 1 && f[r + i - 1]) v = 1;
   const s = i - n;
   if (s >= 0 && P[i] - P[s] === 0) {
    if (j === 1) { if (f[s]) v = 1; }
    else if (s >= 1 && a[s - 1] !== 1 && f[p + s - 1]) v = 1;
   }
   f[r + i] = v;
  }
 }
 if (!f[k * S + L]) return null;
 for (let i = 0; i <= L; i++) b[k * S + i] = Q[L] - Q[i] === 0 ? 1 : 0;
 for (let j = k - 1; j >= 0; j--) {
  const n = c[j], r = j * S, q = (j + 1) * S;
  b[r + L] = 0;
  for (let i = L - 1; i >= 0; i--) {
   let v = 0;
   if (a[i] !== 1 && b[r + i + 1]) v = 1;
   const e = i + n;
   if (e <= L && P[e] - P[i] === 0) {
    if (j === k - 1) { if (b[k * S + e]) v = 1; }
    else if (e < L && a[e] !== 1 && b[q + e + 1]) v = 1;
   }
   b[r + i] = v;
  }
 }
 for (let i = 0; i <= L; i++) D[i] = 0;
 for (let j = 0; j < k; j++) {
  const n = c[j], r = j * S, q = (j + 1) * S;
  for (let s = 0; s + n <= L; s++) {
   const e = s + n;
   if (P[e] - P[s] !== 0) continue;
   let ok = j === 0 ? f[s] === 1 : s >= 1 && a[s - 1] !== 1 && f[r + s - 1] === 1;
   if (!ok) continue;
   ok = j === k - 1 ? b[k * S + e] === 1 : e < L && a[e] !== 1 && b[q + e + 1] === 1;
   if (!ok) continue;
   D[s]++; D[e]--;
  }
 }
 let run = 0;
 for (let i = 0; i < L; i++) {
  run += D[i];
  const kn = a[i];
  let ce = 0;
  if (kn !== 1) for (let j = 0; j <= k; j++) if (f[j * S + i] && b[j * S + i + 1]) { ce = 1; break; }
  const cf = kn !== 2 && run > 0;
  if (kn === 1) { if (!cf) return null; out[i] = 1; }
  else if (kn === 2) { if (!ce) return null; out[i] = 2; }
  else { if (!cf && !ce) return null; out[i] = cf && ce ? 0 : cf ? 1 : 2; }
 }
 return out;
}
function cp(a, c, cap) {
 const L = a.length, k = c.length, S = L + 1;
 if (++w > m) return -1;
 for (let i = 0; i < L; i++) { P[i + 1] = P[i] + (a[i] === 2); Q[i + 1] = Q[i] + (a[i] === 1); }
 for (let i = 0; i <= L; i++) f[i] = Q[i] === 0 ? 1 : 0;
 for (let j = 1; j <= k; j++) {
  const n = c[j - 1], r = j * S, p = (j - 1) * S;
  f[r] = 0;
  for (let i = 1; i <= L; i++) {
   let v = a[i - 1] !== 1 ? f[r + i - 1] : 0;
   const s = i - n;
   if (s >= 0 && P[i] - P[s] === 0) {
    if (j === 1) v += f[s];
    else if (s >= 1 && a[s - 1] !== 1) v += f[p + s - 1];
   }
   f[r + i] = v > cap ? cap + 1 : v;
  }
 }
 return f[k * S + L];
}
function ep(a, c, arr) {
 const L = a.length, k = c.length, cur = new Int8Array(L);
 const min = new Int32Array(k + 1);
 for (let j = k - 1; j >= 0; j--) min[j] = c[j] + (j + 1 < k ? 1 + min[j + 1] : 0);
 (function rec(j, pos) {
  if (j === k) {
   for (let i = pos; i < L; i++) if (a[i] === 1) return;
   arr.push(cur.slice());
   return;
  }
  const n = c[j];
  for (let s = pos; s + min[j] <= L; s++) {
   let bad = false;
   for (let i = pos; i < s; i++) if (a[i] === 1) { bad = true; break; }
   if (bad) break;
   for (let i = s; i < s + n; i++) if (a[i] === 2) { bad = true; break; }
   if (bad) continue;
   const e = s + n;
   if (e < L && a[e] === 1) continue;
   for (let i = s; i < e; i++) cur[i] = 1;
   rec(j + 1, e + 1);
   for (let i = s; i < e; i++) cur[i] = 0;
  }
 })(0, 0);
}
function pp(g, rd, cd) {
 if (!rd) { rd = new Uint8Array(H); rd.fill(1); }
 if (!cd) { cd = new Uint8Array(W); cd.fill(1); }
 for (;;) {
  let more = false;
  for (let y = 0; y < H; y++) {
   if (!rd[y]) continue;
   rd[y] = 0;
   let u = 0;
   for (let x = 0; x < W; x++) { N[x] = g[y * W + x]; if (N[x] === 0) u++; }
   if (!u) continue;
   const r = line(N.subarray(0, W), R[y]);
   if (r === -1) return 3;
   if (r === null) return 2;
   for (let x = 0; x < W; x++) if (out[x] !== N[x]) { g[y * W + x] = out[x]; cd[x] = 1; more = true; }
  }
  for (let x = 0; x < W; x++) {
   if (!cd[x]) continue;
   cd[x] = 0;
   let u = 0;
   for (let y = 0; y < H; y++) { N[y] = g[y * W + x]; if (N[y] === 0) u++; }
   if (!u) continue;
   const r = line(N.subarray(0, H), C[x]);
   if (r === -1) return 3;
   if (r === null) return 2;
   for (let y = 0; y < H; y++) if (out[y] !== N[y]) { g[y * W + x] = out[y]; rd[y] = 1; more = true; }
  }
  if (!more) break;
 }
 for (let i = 0; i < g.length; i++) if (g[i] === 0) return 1;
 return 0;
}
function uk(g) { let n = 0; for (let i = 0; i < g.length; i++) if (g[i] === 0) n++; return n; }
function pb(g) {
 for (;;) {
  let moved = false;
  for (let i = 0; i < g.length; i++) {
   if (g[i] !== 0) continue;
   const y = (i / W) | 0, x = i % W;
   const tA = g.slice(); tA[i] = 1;
   const rdA = new Uint8Array(H), cdA = new Uint8Array(W); rdA[y] = 1; cdA[x] = 1;
   const sA = pp(tA, rdA, cdA);
   if (sA === 0) { g.set(tA); return 0; }
   if (sA === 3) return 3;
   const tB = g.slice(); tB[i] = 2;
   const rdB = new Uint8Array(H), cdB = new Uint8Array(W); rdB[y] = 1; cdB[x] = 1;
   const sB = pp(tB, rdB, cdB);
   if (sB === 0) { g.set(tB); return 0; }
   if (sB === 3) return 3;
   if (sA === 2 && sB === 2) return 2;
   let changed = false;
   if (sA === 2) { g.set(tB); changed = true; }
   else if (sB === 2) { g.set(tA); changed = true; }
   else {
    const rd = new Uint8Array(H), cd = new Uint8Array(W);
    for (let j = 0; j < g.length; j++) {
     if (g[j] === 0 && tA[j] !== 0 && tA[j] === tB[j]) {
      g[j] = tA[j]; rd[(j / W) | 0] = 1; cd[j % W] = 1; changed = true;
     }
    }
    if (changed) {
     const s = pp(g, rd, cd);
     if (s !== 1) return s;
    }
   }
   if (changed) moved = true;
   if (w > m) return 3;
  }
  if (!moved) return 1;
 }
}
function ds(g) {
 if (uk(g) === 0) return g;
 let best = null, bestN = 65;
 for (let y = 0; y < H; y++) {
  let u = 0;
  for (let x = 0; x < W; x++) { N[x] = g[y * W + x]; if (N[x] === 0) u++; }
  if (!u) continue;
  const n = cp(N.subarray(0, W), R[y], 64);
  if (n === -1) return null;
  if (n === 0) return null;
  if (n < bestN) { bestN = n; best = [1, y]; if (n === 2) break; }
 }
 if (bestN > 32) {
  for (let x = 0; x < W && bestN > 2; x++) {
   let u = 0;
   for (let y = 0; y < H; y++) { N[y] = g[y * W + x]; if (N[y] === 0) u++; }
   if (!u) continue;
   const n = cp(N.subarray(0, H), C[x], 64);
   if (n === -1) return null;
   if (n === 0) return null;
   if (n < bestN) { bestN = n; best = [0, x]; if (n === 2) break; }
  }
 }
 if (!best || bestN > 64) {
  const i = g.indexOf(0);
  if (i < 0) return g;
  const y = (i / W) | 0, x = i % W;
  for (const v of [1, 2]) {
   const t = g.slice(); t[i] = v;
   const rd = new Uint8Array(H), cd = new Uint8Array(W); rd[y] = 1; cd[x] = 1;
   const s = pp(t, rd, cd);
   if (s === 0) return t;
   if (s === 1) { const r = ds(t); if (r) return r; }
   if (w > m) return null;
  }
  return null;
 }
 const [isRow, li] = best;
 const L = isRow ? W : H, buf = new Int8Array(L);
 if (isRow) for (let x = 0; x < W; x++) buf[x] = g[li * W + x];
 else for (let y = 0; y < H; y++) buf[y] = g[y * W + li];
 const arr = [];
 ep(buf, isRow ? R[li] : C[li], arr);
 for (const p of arr) {
  const t = g.slice();
  const rd = new Uint8Array(H), cd = new Uint8Array(W);
  if (isRow) {
   rd[li] = 1;
   for (let x = 0; x < W; x++) { t[li * W + x] = p[x] ? 1 : 2; cd[x] = 1; }
  } else {
   cd[li] = 1;
   for (let y = 0; y < H; y++) { t[y * W + li] = p[y] ? 1 : 2; rd[y] = 1; }
  }
  const s = pp(t, rd, cd);
  if (s === 0) return t;
  if (s === 1) { const r = ds(t); if (r) return r; }
  if (w > m) return null;
 }
 return null;
}
function sv() {
 const g = new Int8Array(W * H);
 let s = pp(g);
 if (s === 0) return g;
 if (s === 1) {
  s = pb(g);
  if (s === 0) return g;
 }
 if (s === 1) {
  const r = ds(g);
  if (r) return r;
 }
 return g;
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const T = 750000;
for (let i = 0; i < ids.length; i++) {
 const id = ids[i];
 const lines = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').trim().split('\n');
 [W, H] = lines[0].split(' ').map(Number);
 const cl = l => l.trim() === '0' ? [] : l.trim().split(' ').map(Number);
 R = lines.slice(1, 1 + H).map(cl);
 C = lines.slice(1 + H, 1 + H + W).map(cl);
 su(W, H);
 const share = Math.max(0, Math.floor((T - w) / (ids.length - i)));
 m = w + share;
 const g = share > 0 ? sv() : new Int8Array(W * H);
 const out = [];
 for (let y = 0; y < H; y++) {
  let r = '';
  for (let x = 0; x < W; x++) r += g[y * W + x] === 1 ? '#' : '.';
  out.push(r);
 }
 mkdirSync(join(O, id), { recursive: true });
 writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
