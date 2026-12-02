// SPDX-License-Identifier: MIT
// Deterministic nonogram solver.
//
// Design: exact line solving by forward/backward dynamic programming
// (every placement of a line's blocks consistent with the known cells is
// weighed, and only the cells every placement agrees on are forced),
// constraint propagation to a fixed point over all rows and columns, and
// depth-first search that branches on whole-line placements: at each node
// the line with the fewest unknown cells is picked, its consistent
// placements are counted, and the search tries each placement in turn
// (falling back to branching on a single cell when a line has too many
// placements to enumerate). Any grid satisfying every clue scores, so the
// first solution found is returned.
//
// Determinism: no clock, no randomness, no environment reads, fixed
// iteration orders. Work is bounded by a deterministic counter of line
// solves, shared across the whole set, so a hard puzzle can never blow
// the 60 s wall: a puzzle that exhausts its share is answered with its
// propagated partial grid (unknown cells written empty), which is always
// a validly formatted answer. Stdlib only, no network, no installs.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// A line with more consistent placements than this is branched on by cell,
// not enumerated.
const BRANCH_CAP = 32;
// Total line solves budgeted for the whole set (10 puzzles). Calibrated so
// the run stays far inside the 60 s wall even on a slower machine.
const TOTAL_LINE_SOLVES = 400000;

type Clue = number[];

interface Puzzle {
  width: number;
  height: number;
  rows: Clue[];
  cols: Clue[];
}

// Reusable scratch buffers, sized once per puzzle.
interface Scratch {
  fwd: Uint8Array;
  bwd: Uint8Array;
  cnt: Uint8Array;
  emp: Int32Array;
  fil: Int32Array;
  canEmpty: Uint8Array;
  fillMark: Int32Array;
  rowBuf: Int8Array;
  rowOut: Int8Array;
  colBuf: Int8Array;
  colOut: Int8Array;
  rowDirty: Uint8Array;
  colDirty: Uint8Array;
}

function makeScratch(pz: Puzzle): Scratch {
  const maxLen = Math.max(pz.width, pz.height);
  let maxK = 0;
  for (const c of pz.rows) maxK = Math.max(maxK, c.length);
  for (const c of pz.cols) maxK = Math.max(maxK, c.length);
  return {
    fwd: new Uint8Array((maxK + 1) * (maxLen + 1)),
    bwd: new Uint8Array((maxK + 1) * (maxLen + 2)),
    cnt: new Uint8Array((maxK + 1) * (maxLen + 1)),
    emp: new Int32Array(maxLen + 1),
    fil: new Int32Array(maxLen + 1),
    canEmpty: new Uint8Array(maxLen),
    fillMark: new Int32Array(maxLen + 1),
    rowBuf: new Int8Array(pz.width),
    rowOut: new Int8Array(pz.width),
    colBuf: new Int8Array(pz.height),
    colOut: new Int8Array(pz.height),
    rowDirty: new Uint8Array(pz.height),
    colDirty: new Uint8Array(pz.width),
  };
}

/**
 * Solve one line exactly. `line` holds UNKNOWN/FILLED/EMPTY per cell,
 * `clue` its block lengths. Writes the forced value of every cell into
 * `out` (UNKNOWN where placements disagree) and returns false when no
 * placement fits the known cells.
 */
function solveLine(line: Int8Array, clue: Clue, out: Int8Array, sc: Scratch): boolean {
  const L = line.length;
  const k = clue.length;
  const W1 = L + 1;
  const W2 = L + 2;
  const fwd = sc.fwd;
  const bwd = sc.bwd;
  const emp = sc.emp;
  const fil = sc.fil;
  emp[0] = 0;
  fil[0] = 0;
  for (let i = 0; i < L; i++) {
    emp[i + 1] = emp[i] + (line[i] === EMPTY ? 1 : 0);
    fil[i + 1] = fil[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a: number, b: number): boolean => emp[b] - emp[a] === 0;
  const noFilled = (a: number, b: number): boolean => fil[b] - fil[a] === 0;
  // fwd[j * W1 + i]: blocks 0..j-1 fit in [0, i).
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    fwd[base] = 0; // no block fits in zero cells
    for (let i = 1; i <= L; i++) {
      let ok = 0;
      if (fwd[base + i - 1] === 1 && line[i - 1] !== FILLED) ok = 1;
      else {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1 ? 1 : 0;
          else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1) ok = 1;
        }
      }
      fwd[base + i] = ok;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;
  // bwd[j * W2 + i]: blocks j..k-1 fit in [i, L).
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    bwd[base + L] = 0; // blocks remain but no cells are left
    for (let i = L - 1; i >= 0; i--) {
      let ok = 0;
      if (line[i] !== FILLED && bwd[base + i + 1] === 1) ok = 1;
      else {
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1 ? 1 : 0;
          else if (e < L && line[e] !== FILLED && bwd[next + e + 1] === 1) ok = 1;
        }
      }
      bwd[base + i] = ok;
    }
  }
  // A cell can be empty when some split of the blocks leaves it out.
  const canEmpty = sc.canEmpty;
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) {
      canEmpty[c] = 0;
      continue;
    }
    let ce = 0;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        ce = 1;
        break;
      }
    }
    canEmpty[c] = ce;
  }
  // A cell can be filled when some block placement covers it.
  const fillMark = sc.fillMark;
  for (let i = 0; i <= L; i++) fillMark[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      let left: boolean;
      if (j === 0) left = fwd[s] === 1;
      else left = s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      let right: boolean;
      if (j === k - 1) right = bwd[k * W2 + e] === 1;
      else right = e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      fillMark[s]++;
      fillMark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += fillMark[c];
    const f = run > 0;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

/** Count the consistent placements of a line, capped at cap + 1. */
function countPlacements(line: Int8Array, clue: Clue, cap: number, sc: Scratch): number {
  const L = line.length;
  const k = clue.length;
  const W1 = L + 1;
  const cnt = sc.cnt;
  const emp = sc.emp;
  const fil = sc.fil;
  emp[0] = 0;
  fil[0] = 0;
  for (let i = 0; i < L; i++) {
    emp[i + 1] = emp[i] + (line[i] === EMPTY ? 1 : 0);
    fil[i + 1] = fil[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a: number, b: number): boolean => emp[b] - emp[a] === 0;
  const noFilled = (a: number, b: number): boolean => fil[b] - fil[a] === 0;
  for (let i = 0; i <= L; i++) cnt[i] = noFilled(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    cnt[base] = 0; // no block fits in zero cells
    for (let i = 1; i <= L; i++) {
      let v = 0;
      if (line[i - 1] !== FILLED) v = cnt[base + i - 1];
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        if (j === 1) v += cnt[s];
        else if (s >= 1 && line[s - 1] !== FILLED) v += cnt[prev + s - 1];
      }
      cnt[base + i] = v > cap ? cap + 1 : v;
    }
  }
  return cnt[k * W1 + L];
}

/**
 * Enumerate every consistent placement of a line into `out` (each a full
 * line of 0 = empty, 1 = filled), in deterministic leftmost-first order.
 */
function enumPlacements(line: Int8Array, clue: Clue, out: Int8Array[]): void {
  const L = line.length;
  const k = clue.length;
  const cur = new Int8Array(L);
  // minLen[j]: cells blocks j..k-1 need at minimum, gaps included
  // (one empty cell between consecutive blocks, none after the last).
  const minLen = new Int32Array(k + 1);
  for (let j = k - 1; j >= 0; j--) minLen[j] = clue[j] + (j + 1 < k ? 1 + minLen[j + 1] : 0);
  const rec = (j: number, pos: number): void => {
    if (j === k) {
      for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
      out.push(cur.slice());
      return;
    }
    const len = clue[j];
    for (let s = pos; s + minLen[j] <= L; s++) {
      // Gap [pos, s) must hold no filled cell; a filled cell there blocks
      // every later start too.
      let blocked = false;
      for (let i = pos; i < s; i++) {
        if (line[i] === FILLED) {
          blocked = true;
          break;
        }
      }
      if (blocked) break;
      // Block [s, s+len) must hold no empty cell.
      let bad = false;
      for (let i = s; i < s + len; i++) {
        if (line[i] === EMPTY) {
          bad = true;
          break;
        }
      }
      if (bad) continue;
      const e = s + len;
      // The separator cell after the block (or the tail, for the last
      // block) must be empty-able.
      if (e < L && line[e] === FILLED) continue;
      for (let i = s; i < e; i++) cur[i] = 1;
      rec(j + 1, e + 1);
      for (let i = s; i < e; i++) cur[i] = 0;
    }
  };
  rec(0, 0);
}

// Propagation status codes.
const ST_SOLVED = 0;
const ST_STUCK = 1;
const ST_CONTRADICTION = 2;
const ST_OVER = 3;

interface Work {
  n: number;
  limit: number;
}

/** Whether a full grid satisfies every clue. */
function verifyGrid(pz: Puzzle, grid: Int8Array): boolean {
  const { width: W, height: H } = pz;
  const runs = (get: (i: number) => number, n: number): number[] => {
    const out: number[] = [];
    let r = 0;
    for (let i = 0; i < n; i++) {
      if (get(i) === FILLED) r++;
      else if (r > 0) {
        out.push(r);
        r = 0;
      }
    }
    if (r > 0) out.push(r);
    return out;
  };
  const same = (a: number[], b: number[]): boolean =>
    a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(runs((x) => grid[y * W + x], W), pz.rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    if (!same(runs((y) => grid[y * W + x], H), pz.cols[x])) return false;
  }
  return true;
}

/**
 * Line solving to a fixed point on `grid` (changed in place).
 * Returns ST_SOLVED / ST_STUCK / ST_CONTRADICTION / ST_OVER.
 */
function propagate(pz: Puzzle, grid: Int8Array, sc: Scratch, work: Work): number {
  const { width: W, height: H } = pz;
  const rowDirty = sc.rowDirty;
  const colDirty = sc.colDirty;
  rowDirty.fill(1);
  colDirty.fill(1);
  for (;;) {
    let more = false;
    for (let y = 0; y < H; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      let unk = 0;
      for (let x = 0; x < W; x++) {
        const v = grid[y * W + x];
        sc.rowBuf[x] = v;
        if (v === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      if (++work.n > work.limit) return ST_OVER;
      if (!solveLine(sc.rowBuf, pz.rows[y], sc.rowOut, sc)) return ST_CONTRADICTION;
      for (let x = 0; x < W; x++) {
        if (sc.rowOut[x] !== sc.rowBuf[x]) {
          grid[y * W + x] = sc.rowOut[x];
          colDirty[x] = 1;
          more = true;
        }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) {
        const v = grid[y * W + x];
        sc.colBuf[y] = v;
        if (v === UNKNOWN) unk++;
      }
      if (unk === 0) continue;
      if (++work.n > work.limit) return ST_OVER;
      if (!solveLine(sc.colBuf, pz.cols[x], sc.colOut, sc)) return ST_CONTRADICTION;
      for (let y = 0; y < H; y++) {
        if (sc.colOut[y] !== sc.colBuf[y]) {
          grid[y * W + x] = sc.colOut[y];
          rowDirty[y] = 1;
          more = true;
        }
      }
    }
    if (!more) break;
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return ST_STUCK;
  return verifyGrid(pz, grid) ? ST_SOLVED : ST_CONTRADICTION;
}

/**
 * Depth-first search for one solution. Returns the solved grid, or null
 * when the search fails or the work budget runs out.
 */
function dfs(pz: Puzzle, grid: Int8Array, sc: Scratch, work: Work): Int8Array | null {
  const st = propagate(pz, grid, sc, work);
  if (st === ST_SOLVED) return grid;
  if (st !== ST_STUCK) return null;
  const { width: W, height: H } = pz;
  // Branching line: the row or column with the fewest unknown cells.
  let isRow = true;
  let lineIdx = -1;
  let fewest = Infinity;
  for (let y = 0; y < H; y++) {
    let unk = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) unk++;
    if (unk > 0 && unk < fewest) {
      fewest = unk;
      isRow = true;
      lineIdx = y;
      if (unk === 1) break;
    }
  }
  if (fewest !== 1) {
    for (let x = 0; x < W; x++) {
      let unk = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) unk++;
      if (unk > 0 && unk < fewest) {
        fewest = unk;
        isRow = false;
        lineIdx = x;
        if (unk === 1) break;
      }
    }
  }
  if (lineIdx < 0) return null;
  // Copy the branching line into a buffer and count its placements.
  const len = isRow ? W : H;
  const buf = new Int8Array(len);
  if (isRow) {
    for (let x = 0; x < W; x++) buf[x] = grid[lineIdx * W + x];
  } else {
    for (let y = 0; y < H; y++) buf[y] = grid[y * W + lineIdx];
  }
  const clue = isRow ? pz.rows[lineIdx] : pz.cols[lineIdx];
  const count = countPlacements(buf, clue, BRANCH_CAP, sc);
  if (count > BRANCH_CAP || count === 0) {
    // Too many placements to enumerate (or none): branch on the line's
    // first unknown cell instead, filled first.
    let cell = -1;
    for (let i = 0; i < len; i++) {
      if (buf[i] === UNKNOWN) {
        cell = isRow ? lineIdx * W + i : i * W + lineIdx;
        break;
      }
    }
    if (cell < 0) return null;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const r = dfs(pz, g, sc, work);
      if (r !== null) return r;
      if (work.n > work.limit) return null;
    }
    return null;
  }
  const placements: Int8Array[] = [];
  enumPlacements(buf, clue, placements);
  for (const p of placements) {
    const g = grid.slice();
    if (isRow) {
      for (let x = 0; x < W; x++) g[lineIdx * W + x] = p[x] === 1 ? FILLED : EMPTY;
    } else {
      for (let y = 0; y < H; y++) g[y * W + lineIdx] = p[y] === 1 ? FILLED : EMPTY;
    }
    const r = dfs(pz, g, sc, work);
    if (r !== null) return r;
    if (work.n > work.limit) return null;
  }
  return null;
}

function solvePuzzle(pz: Puzzle, work: Work): Int8Array {
  const sc = makeScratch(pz);
  const grid = new Int8Array(pz.width * pz.height);
  const st = propagate(pz, grid, sc, work);
  if (st === ST_SOLVED) return grid;
  if (st !== ST_STUCK) return grid;
  return dfs(pz, grid, sc, work) ?? grid;
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l: string): Clue => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

function gridText(pz: Puzzle, grid: Int8Array): string {
  const { width: W, height: H } = pz;
  const out: string[] = [];
  for (let y = 0; y < H; y++) {
    let row = '';
    for (let x = 0; x < W; x++) row += grid[y * W + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const work: Work = { n: 0, limit: 0 };
for (let i = 0; i < ids.length; i++) {
  const id = ids[i];
  const pz = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  // Each puzzle gets an equal share of the remaining global budget.
  const remaining = ids.length - i;
  const share = Math.floor((TOTAL_LINE_SOLVES - work.n) / remaining);
  work.limit = work.n + Math.max(0, share);
  const grid = share > 0 ? solvePuzzle(pz, work) : new Int8Array(pz.width * pz.height);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(pz, grid));
}
