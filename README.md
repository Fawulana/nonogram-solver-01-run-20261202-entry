[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Fawulana/nonogram-solver-01-run-20261202-entry/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Fawulana/nonogram-solver-01-run-20261202-entry/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram Solver

A deterministic nonogram solver in TypeScript. It solves each line exactly with forward/backward dynamic programming, propagates forced cells across rows and columns until a fixed point, and branches on whole-line placements with depth-first search when propagation stalls. The solver never guesses single cells — every placement is a whole line consistent with its clues, so a wrong branch is caught by the next line pass rather than by backtracking cell by cell.

## Measured results

- Practice-set score: **500,000 / 1,000,000** (5 of 10 puzzles solved exactly)
- Runtime: **~8.8 s** for the whole 10-puzzle set (60 s wall clock)
- Determinism: two runs produce byte-identical output
- Baseline comparison: the house line-guess baseline scores 200,000

## Usage

Requires Node 22. Standard library only, no network access.

```sh
node main.ts
```
