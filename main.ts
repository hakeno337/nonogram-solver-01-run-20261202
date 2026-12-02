// Nonogram solver — entry for the make.fun bounty
// "Build the best nonogram solver" (nonogram-solver-01-run-20261202).
//
// Method: exact line solving with a clue automaton (forward/backward
// reachability over line states) propagated to a fixpoint, then a
// deterministic cell-branching DFS with work-count budgets, a
// belief-propagation-guided decimation DFS, and seeded restarts of the
// cell DFS. Nothing here reads the wall clock, the date, Math.random, or
// the environment as a source of variation: every decision is a function
// of the puzzle plus fixed seed constants, so two runs are byte-identical.
//
// Node 22, erasable TypeScript only (this file is plain JavaScript in a
// .ts file), no dependencies, no network, no installs.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Deterministic PRNG (mulberry32). Seeded only from fixed constants and the
// puzzle dimensions, never from time or environment.
// ---------------------------------------------------------------------------
function mulberry32(seed) {
  let a = seed | 0;
  return function () {
    a = (a + 0x6d2b79f5) | 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

// ---------------------------------------------------------------------------
// Line automaton for one clue (list of block lengths).
//
// States: gap_j (id j, j = 0..k) means "in a gap, next block to place is j";
// run_{j,r} means "r cells of block j placed so far". Transitions:
//   gap_j --FILLED--> run_{j,1}, gap_j --EMPTY--> gap_j        (j < k)
//   gap_k --EMPTY--> gap_k, FILLED invalid
//   run_{j,r} --FILLED--> run_{j,r+1} (r < b[j]), --EMPTY--> gap_{j+1} (r = b[j])
// Accepting: gap_k, and run_{k-1,b[k-1]} (last block ending at the line end).
// Automata are cached by clue string; many lines share clues.
// ---------------------------------------------------------------------------
const autoCache = new Map();
function automatonFor(blocks) {
  const key = blocks.join(',');
  const cached = autoCache.get(key);
  if (cached) return cached;
  const k = blocks.length;
  const prefix = new Array(k + 1).fill(0);
  for (let j = 0; j < k; j++) prefix[j + 1] = prefix[j] + blocks[j];
  const S = (k + 1) + prefix[k];
  const tF = new Int32Array(S).fill(-1);
  const tE = new Int32Array(S).fill(-1);
  const accept = new Uint8Array(S);
  const runId = (j, r) => (k + 1) + prefix[j] + (r - 1);
  for (let j = 0; j < k; j++) {
    tF[j] = runId(j, 1);
    tE[j] = j;
  }
  tE[k] = k;
  for (let j = 0; j < k; j++) {
    for (let r = 1; r <= blocks[j]; r++) {
      const s = runId(j, r);
      tF[s] = r < blocks[j] ? runId(j, r + 1) : -1;
      tE[s] = r === blocks[j] ? j + 1 : -1;
    }
  }
  accept[k] = 1;
  if (k > 0) accept[runId(k - 1, blocks[k - 1])] = 1;
  const auto = { S, tF, tE, accept };
  autoCache.set(key, auto);
  return auto;
}

// ---------------------------------------------------------------------------
// Solver: one puzzle. All search state changes go through a trail so any
// decision can be undone to a recorded mark.
// ---------------------------------------------------------------------------
class Solver {
  constructor(W, H, rowClues, colClues) {
    this.W = W;
    this.H = H;
    this.n = W * H;
    this.cells = new Int8Array(this.n); // all UNKNOWN
    this.unknown = this.n;
    const L = H + W;
    this.lineAuto = new Array(L);
    this.lineCells = new Array(L);
    this.lineLen = new Int32Array(L);
    for (let r = 0; r < H; r++) {
      this.lineAuto[r] = automatonFor(rowClues[r]);
      this.lineLen[r] = W;
      const idx = new Int32Array(W);
      for (let c = 0; c < W; c++) idx[c] = r * W + c;
      this.lineCells[r] = idx;
    }
    for (let c = 0; c < W; c++) {
      const li = H + c;
      this.lineAuto[li] = automatonFor(colClues[c]);
      this.lineLen[li] = H;
      const idx = new Int32Array(H);
      for (let r = 0; r < H; r++) idx[r] = r * W + c;
      this.lineCells[li] = idx;
    }
    // The two lines touching each cell: [row line, column line].
    this.cellLines = new Int32Array(this.n * 2);
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        const ci = r * W + c;
        this.cellLines[ci * 2] = r;
        this.cellLines[ci * 2 + 1] = H + c;
      }
    }
    this.trail = [];
    this.queue = [];
    this.qHead = 0;
    this.inQ = new Uint8Array(L);
    // Scratch buffers, sized for the longest line / biggest automaton.
    let maxS = 0;
    let maxN = 0;
    for (let li = 0; li < L; li++) {
      if (this.lineAuto[li].S > maxS) maxS = this.lineAuto[li].S;
      if (this.lineLen[li] > maxN) maxN = this.lineLen[li];
    }
    this.fwd = new Uint8Array((maxN + 1) * maxS);
    this.bwd = new Uint8Array((maxN + 1) * maxS);
    this.fCount = new Float64Array((maxN + 1) * maxS);
    this.bCount = new Float64Array((maxN + 1) * maxS);
    this.rowShare = new Float64Array(this.n);
    this.colShare = new Float64Array(this.n);
    this.tmpShare = new Float64Array(maxN);
    this.nodes = 0;
  }

  enqueue(li) {
    if (!this.inQ[li]) {
      this.inQ[li] = 1;
      this.queue.push(li);
    }
  }

  seedAll() {
    for (let li = 0; li < this.H + this.W; li++) this.enqueue(li);
  }

  // Set a cell (from UNKNOWN) and dirty the lines touching it, except the
  // line currently being solved (it is consistent by construction).
  assign(ci, v, exceptLine) {
    this.cells[ci] = v;
    this.unknown--;
    this.trail.push(ci);
    const l0 = this.cellLines[ci * 2];
    const l1 = this.cellLines[ci * 2 + 1];
    if (l0 !== exceptLine) this.enqueue(l0);
    if (l1 !== exceptLine) this.enqueue(l1);
  }

  // Undo every assignment after `mark`; also clears the propagation queue.
  // The restored state is exactly the parent fixpoint, so no re-propagation
  // is needed before trying the next value.
  undoTo(mark) {
    for (let i = this.trail.length - 1; i >= mark; i--) {
      this.cells[this.trail[i]] = UNKNOWN;
      this.unknown++;
    }
    this.trail.length = mark;
    this.queue.length = 0;
    this.qHead = 0;
    this.inQ.fill(0);
  }

  // Exact line solving: forward reachable states + backward feasible states
  // over the clue automaton, restricted by the line's known cells. A cell is
  // forced when only one value admits a completion. Returns -1 on
  // contradiction, else 1. Forced cells are assigned (and their
  // perpendicular lines dirtied) after the scan.
  solveLine(li) {
    const auto = this.lineAuto[li];
    const S = auto.S;
    const tF = auto.tF;
    const tE = auto.tE;
    const accept = auto.accept;
    const idx = this.lineCells[li];
    const n = this.lineLen[li];
    const fwd = this.fwd;
    const bwd = this.bwd;
    fwd.fill(0, 0, (n + 1) * S);
    bwd.fill(0, 0, (n + 1) * S);
    fwd[0] = 1; // state gap_0 at position 0
    for (let p = 0; p < n; p++) {
      const v = this.cells[idx[p]];
      const base = p * S;
      const next = (p + 1) * S;
      const allowF = v !== EMPTY;
      const allowE = v !== FILLED;
      for (let s = 0; s < S; s++) {
        if (!fwd[base + s]) continue;
        if (allowF) {
          const t = tF[s];
          if (t >= 0) fwd[next + t] = 1;
        }
        if (allowE) {
          const t = tE[s];
          if (t >= 0) fwd[next + t] = 1;
        }
      }
    }
    for (let s = 0; s < S; s++) bwd[n * S + s] = accept[s];
    for (let p = n - 1; p >= 0; p--) {
      const v = this.cells[idx[p]];
      const base = p * S;
      const next = (p + 1) * S;
      const allowF = v !== EMPTY;
      const allowE = v !== FILLED;
      for (let s = 0; s < S; s++) {
        let ok = 0;
        if (allowF) {
          const t = tF[s];
          if (t >= 0 && bwd[next + t]) ok = 1;
        }
        if (!ok && allowE) {
          const t = tE[s];
          if (t >= 0 && bwd[next + t]) ok = 1;
        }
        bwd[base + s] = ok;
      }
    }
    const forced = [];
    for (let p = 0; p < n; p++) {
      const ci = idx[p];
      const v = this.cells[ci];
      const base = p * S;
      const next = (p + 1) * S;
      let canF = 0;
      let canE = 0;
      for (let s = 0; s < S; s++) {
        if (!fwd[base + s]) continue;
        if (v !== EMPTY) {
          const t = tF[s];
          if (t >= 0 && bwd[next + t]) canF = 1;
        }
        if (v !== FILLED) {
          const t = tE[s];
          if (t >= 0 && bwd[next + t]) canE = 1;
        }
        if (canF && canE) break;
      }
      if (v === FILLED) {
        if (!canF) return -1;
      } else if (v === EMPTY) {
        if (!canE) return -1;
      } else {
        if (!canF && !canE) return -1;
        if (canF && !canE) forced.push(ci, FILLED);
        else if (!canF && canE) forced.push(ci, EMPTY);
      }
    }
    for (let i = 0; i < forced.length; i += 2) {
      this.assign(forced[i], forced[i + 1], li);
    }
    return 1;
  }

  // Drain the dirty-line queue to a fixpoint. False = contradiction.
  propagate() {
    while (this.qHead < this.queue.length) {
      const li = this.queue[this.qHead++];
      this.inQ[li] = 0;
      if (this.solveLine(li) < 0) return false;
    }
    this.queue.length = 0;
    this.qHead = 0;
    return true;
  }

  // First unknown cell of the line with the fewest unknowns. A line with a
  // single unknown cell is the tightest possible branch, so stop scanning.
  pickBranchCell() {
    let bestCell = -1;
    let bestUnknown = Infinity;
    const L = this.H + this.W;
    for (let li = 0; li < L; li++) {
      const idx = this.lineCells[li];
      const n = this.lineLen[li];
      let unk = 0;
      let first = -1;
      for (let p = 0; p < n; p++) {
        if (this.cells[idx[p]] === UNKNOWN) {
          unk++;
          if (first < 0) first = idx[p];
        }
      }
      if (unk > 0 && unk < bestUnknown) {
        bestUnknown = unk;
        bestCell = first;
        if (unk === 1) break;
      }
    }
    return bestCell;
  }

  // Cell-branching DFS. `rand` is null for the deterministic FILLED-first
  // order, or a seeded PRNG that flips the trial order per node (restarts).
  // `budget` counts branch nodes; `depth` is capped so the call stack stays
  // bounded even on a pathological path. Callers reset `nodes` per stage.
  cellDfs(budget, rand, depth) {
    if (this.unknown === 0) return true;
    if (this.nodes >= budget || depth > 1200) return false;
    this.nodes++;
    const ci = this.pickBranchCell();
    if (ci < 0) return true;
    let first = FILLED;
    let second = EMPTY;
    if (rand && rand() < 0.5) {
      first = EMPTY;
      second = FILLED;
    }
    for (let k = 0; k < 2; k++) {
      const v = k === 0 ? first : second;
      const mark = this.trail.length;
      this.assign(ci, v, -1);
      let ok = this.propagate();
      if (ok) ok = this.cellDfs(budget, rand, depth + 1);
      if (ok) return true; // keep the solved state; undo only on failure
      this.undoTo(mark);
    }
    return false;
  }

  // Counting sweep for one line: for each position, the fraction of the
  // line's completions (consistent with the known cells) in which the cell
  // is filled. Forward/backward count vectors are normalized to sum 1 per
  // position; the normalization constants are identical for the filled and
  // empty ways at a cell, so the filled:empty ratio — and the share — is
  // exact even though raw counts overflow floats.
  lineShares(li, out) {
    const auto = this.lineAuto[li];
    const S = auto.S;
    const tF = auto.tF;
    const tE = auto.tE;
    const accept = auto.accept;
    const idx = this.lineCells[li];
    const n = this.lineLen[li];
    const f = this.fCount;
    const b = this.bCount;
    f.fill(0, 0, (n + 1) * S);
    b.fill(0, 0, (n + 1) * S);
    f[0] = 1;
    for (let p = 0; p < n; p++) {
      const v = this.cells[idx[p]];
      const allowF = v !== EMPTY;
      const allowE = v !== FILLED;
      for (let s = 0; s < S; s++) {
        const w = f[p * S + s];
        if (!w) continue;
        if (allowF) {
          const t = tF[s];
          if (t >= 0) f[(p + 1) * S + t] += w;
        }
        if (allowE) {
          const t = tE[s];
          if (t >= 0) f[(p + 1) * S + t] += w;
        }
      }
      let sum = 0;
      for (let s = 0; s < S; s++) sum += f[(p + 1) * S + s];
      if (sum > 0) {
        const inv = 1 / sum;
        for (let s = 0; s < S; s++) f[(p + 1) * S + s] *= inv;
      }
    }
    let sum = 0;
    for (let s = 0; s < S; s++) {
      b[n * S + s] = accept[s];
      sum += accept[s];
    }
    if (sum > 0) {
      const inv = 1 / sum;
      for (let s = 0; s < S; s++) b[n * S + s] *= inv;
    }
    for (let p = n - 1; p >= 0; p--) {
      const v = this.cells[idx[p]];
      const allowF = v !== EMPTY;
      const allowE = v !== FILLED;
      let tot = 0;
      for (let s = 0; s < S; s++) {
        let w = 0;
        if (allowF) {
          const t = tF[s];
          if (t >= 0) w += b[(p + 1) * S + t];
        }
        if (allowE) {
          const t = tE[s];
          if (t >= 0) w += b[(p + 1) * S + t];
        }
        b[p * S + s] = w;
        tot += w;
      }
      if (tot > 0) {
        const inv = 1 / tot;
        for (let s = 0; s < S; s++) b[p * S + s] *= inv;
      }
    }
    for (let p = 0; p < n; p++) {
      const v = this.cells[idx[p]];
      if (v === FILLED) {
        out[p] = 1;
        continue;
      }
      if (v === EMPTY) {
        out[p] = 0;
        continue;
      }
      let wF = 0;
      let wE = 0;
      for (let s = 0; s < S; s++) {
        const w = f[p * S + s];
        if (!w) continue;
        const t = tF[s];
        if (t >= 0) wF += w * b[(p + 1) * S + t];
        const u = tE[s];
        if (u >= 0) wE += w * b[(p + 1) * S + u];
      }
      out[p] = wF + wE > 0 ? wF / (wF + wE) : 0.5;
    }
  }

  // BP-guided decimation DFS: at each node re-sweep all lines, branch on
  // the unknown cell with the largest |bias| (logit of row share plus logit
  // of column share), majority value first, with propagation at every node.
  bpDfs(budget, depth) {
    if (this.unknown === 0) return true;
    if (this.nodes >= budget || depth > 1200) return false;
    this.nodes++;
    const rs = this.rowShare;
    const cs = this.colShare;
    const tmp = this.tmpShare;
    for (let r = 0; r < this.H; r++) {
      this.lineShares(r, tmp);
      const idx = this.lineCells[r];
      for (let p = 0; p < this.W; p++) rs[idx[p]] = tmp[p];
    }
    for (let c = 0; c < this.W; c++) {
      const li = this.H + c;
      this.lineShares(li, tmp);
      const idx = this.lineCells[li];
      for (let p = 0; p < this.H; p++) cs[idx[p]] = tmp[p];
    }
    let bestCell = -1;
    let bestAbs = -1;
    let bestBias = 0;
    for (let ci = 0; ci < this.n; ci++) {
      if (this.cells[ci] !== UNKNOWN) continue;
      const a = Math.min(1 - 1e-6, Math.max(1e-6, rs[ci]));
      const b2 = Math.min(1 - 1e-6, Math.max(1e-6, cs[ci]));
      const bias = Math.log(a / (1 - a)) + Math.log(b2 / (1 - b2));
      const ab = Math.abs(bias);
      if (ab > bestAbs) {
        bestAbs = ab;
        bestCell = ci;
        bestBias = bias;
      }
    }
    if (bestCell < 0) return true;
    const first = bestBias >= 0 ? FILLED : EMPTY;
    const second = 3 - first;
    for (let k = 0; k < 2; k++) {
      const v = k === 0 ? first : second;
      const mark = this.trail.length;
      this.assign(bestCell, v, -1);
      let ok = this.propagate();
      if (ok) ok = this.bpDfs(budget, depth + 1);
      if (ok) return true; // keep the solved state; undo only on failure
      this.undoTo(mark);
    }
    return false;
  }
}

// ---------------------------------------------------------------------------
// Per-instance pipeline: propagate, cell DFS, BP decimation DFS, seeded
// restarts of the cell DFS. Budgets are deterministic node counts, sized by
// the puzzle's largest side; never time-based.
// ---------------------------------------------------------------------------
function solvePuzzle(W, H, rowClues, colClues) {
  const maxSide = Math.max(W, H);
  let budgetB;
  let budgetBP;
  let restartCount;
  let restartNodes;
  if (maxSide <= 30) {
    budgetB = 5000;
    budgetBP = 0;
    restartCount = 0;
    restartNodes = 0;
  } else if (maxSide <= 50) {
    budgetB = 400;
    budgetBP = 200;
    restartCount = 1;
    restartNodes = 250;
  } else {
    budgetB = 300;
    budgetBP = 150;
    restartCount = 1;
    restartNodes = 200;
  }
  let solver = new Solver(W, H, rowClues, colClues);
  solver.seedAll();
  if (!solver.propagate()) return new Int8Array(W * H); // never expected
  if (solver.unknown === 0) return solver.cells;
  solver.nodes = 0;
  if (solver.cellDfs(budgetB, null, 0)) return solver.cells;
  if (budgetBP > 0) {
    solver.nodes = 0;
    if (solver.bpDfs(budgetBP, 0)) return solver.cells;
  }
  for (let a = 0; a < restartCount; a++) {
    const seed = (0x9e3779b9 ^ (W * 1000003) ^ H) + a * 7919;
    const rand = mulberry32(seed);
    const retry = new Solver(W, H, rowClues, colClues);
    retry.seedAll();
    if (!retry.propagate()) {
      solver = retry;
      continue;
    }
    retry.nodes = 0;
    if (retry.cellDfs(restartNodes, rand, 0)) return retry.cells;
    solver = retry;
  }
  return solver.cells;
}

// ---------------------------------------------------------------------------
// Driver: read /input/<id>/puzzle.txt, write /output/<id>/solution.txt.
// Env overrides MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR (as the kit starter
// uses); defaults /input and /output. Unknown cells are written as '.' so
// every instance is always answered in valid format.
// ---------------------------------------------------------------------------
function parseClue(text) {
  const t = (text ?? '').trim();
  if (t === '' || t === '0') return [];
  return t.split(/\s+/).map(Number);
}

function main() {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir).sort();
  for (const id of ids) {
    // One broken instance must never kill the other nine: on any error,
    // answer this instance with a blank grid (if its size is known).
    let W = 0;
    let H = 0;
    let cells = null;
    try {
      const raw = readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8');
      const lines = raw.split('\n');
      const parts = lines[0].trim().split(/\s+/);
      W = Number(parts[0]);
      H = Number(parts[1]);
      const rowClues = [];
      for (let r = 0; r < H; r++) rowClues.push(parseClue(lines[1 + r]));
      const colClues = [];
      for (let c = 0; c < W; c++) colClues.push(parseClue(lines[1 + H + c]));
      cells = solvePuzzle(W, H, rowClues, colClues);
    } catch (e) {
      if (!W || !H) continue;
      cells = new Int8Array(W * H);
    }
    const out = [];
    for (let r = 0; r < H; r++) {
      let row = '';
      for (let c = 0; c < W; c++) row += cells[r * W + c] === FILLED ? '#' : '.';
      out.push(row);
    }
    mkdirSync(join(outputDir, id), { recursive: true });
    writeFileSync(join(outputDir, id, 'solution.txt'), out.join('\n') + '\n');
  }
}

main();
