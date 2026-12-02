[![Nonogram Solver](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/hakeno337/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/hakeno337/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver

A deterministic nonogram solver for the make.fun bounty
"Build the best nonogram solver". One `main.ts`, no dependencies, no
network — it reads `/input/<id>/puzzle.txt` for ten instances and writes
`/output/<id>/solution.txt` for each, inside a single 60-second wall
budgeted by work counts, never by the clock.

## How it works

- **Exact line solving.** Each clue becomes a small automaton (gap / run
  states). Forward reachable states plus backward feasible states over
  that automaton decide, for every cell of a line, whether it can be
  filled, can be empty, or is forced — exactly, without enumerating
  placements.
- **Propagation to a fixpoint.** A dirty-line queue re-solves lines until
  nothing else is forced. All state changes go through a trail, so any
  decision can be undone to a recorded mark.
- **Cell-branching DFS.** Branches on the first unknown cell of the line
  with the fewest unknowns, FILLED first, with a deterministic node
  budget per puzzle size.
- **BP-guided decimation DFS.** A counting sweep over the same automaton
  gives each cell's filled share per line; the solver branches on the
  unknown cell with the largest |logit(row share) + logit(col share)|,
  majority value first.
- **Seeded restarts.** Short restarts of the cell DFS with a mulberry32
  PRNG seeded from fixed constants and the puzzle dimensions flip the
  trial order per node. No wall clock, no `Math.random`, no environment
  reads — two runs produce byte-identical output.

## Practice results (kit practice set)

| Instance | Size | Solved |
| --- | --- | --- |
| i001–i004, i006 | 17–49 a side | ✅ |
| i005, i007–i010 | 43–69 a side | ❌ (partial grids, format-valid) |

5/10 solved → practice score 500,000, above the house baseline
(line-guess 1.0.0, 200,000 on the same set). Full practice set runs in
~15 s locally, comfortably inside the 60 s wall.
