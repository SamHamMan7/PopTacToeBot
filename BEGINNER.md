# Beginner Reincarnation search

This experiment uses the default 8 × 8 GameState with eight checkers each.
It asks whether Blue can force a terminal win by an odd turn limit.
One turn means one player's action. A timeout of the game horizon counts
as failure for Blue even when Blue could win later. An interrupted run
makes no claim for unfinished opening classes.

## Build and run from the repository root

Use GCC with C++20. OpenMP parallelizes the ten opening classes.
Each worker allocates about 96 MiB for its cache. The limit defaults to 11.

```sh
g++ -O3 -std=c++20 -march=native -fopenmp beginner.cpp -o beginner
OMP_NUM_THREADS=4 ./beginner 11
OMP_NUM_THREADS=9 ./beginner 13
g++ -O3 -std=c++20 -march=native beginner_defense.cpp -o defense
mkdir -p defense-run
cd defense-run
../defense
../defense check
```

The last two commands write and read ten defense9-*.bin files in the working
directory. Generation replaces files of those names. The replay covers nine
turns regardless of the search executable's limit. Each byte is a zero-based
row-major Red target at an ongoing Red node in preorder. At Blue nodes the
checker visits every legal move in the existing rules engine's order. It
rejects illegal or missing replies, trailing data and any terminal Blue win.
A stream is specific to its opening square and the engine's move order.

## Why the reductions work

Reflections and rotations give representatives 0, 1, 2, 3, 9, 10, 11, 18, 19,
27. Each number is 8 times the row plus column, both zero-based.
Only squares with a Blue neighbor can win immediately for Blue on an
ongoing board. Without such a neighbor, no Blue checker can move and no
line can include the new checker. This only prunes Blue's final turn.
Earlier immediate checks are short circuits. The ordinary loop still
tries all required targets. A simultaneous line is a draw.

An odd horizon makes odd remaining depth Blue's turn. A color's reserve
equals eight minus its board population. No travel can occur in this search.
Cache lookups compare both complete boards and remaining depth. Repeated
states are evaluated with a decreasing turn budget. Ignoring automatic
repetition draws gives Blue at least as much opportunity to win, so a
negative result also excludes a forced win with those draws.

## Reproduction checks

The seeded transition test compared 294,384 transitions with GameState.
The search returned zero winning classes at 7, 9 and 11 turns. The independent
reference replay accepted the ten nine-turn streams (2,222,546 bytes total).
A truncated first stream was rejected. Visits count move evaluations,
including immediate probes, not distinct positions. Thread scheduling can
change cache reuse. No result here establishes a draw or a Red win.
The Lean development for the Torus release does not cover these experiments.
