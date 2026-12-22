# An improved upper bound on the size of sorting networks

[![Hexagon: 2612.05442v1](https://img.shields.io/badge/Hexagon-2612.05442v1-4F46A5)](https://hexagonmath.org/2612.05442v1)

**For every positive integer $n$ there is a sorting network with at most $6.67\,n\log_2 n+O(n)$ comparators.** One absolute constant in the linear term works for all widths.

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Numerical certificate](data/walk.txt.xz) · [Interval verifier](verify/walk.cpp) · [Second verifier](verify/second/second.hpp) · [Lean implication](lean/README.md)

## Comparison

A comparator on $i<j$ sends the minimum to $i$ and the maximum to $j$. The list is fixed before the input. Its length is the size, with no restriction on depth. The bounds below all have the form $S(n)\le c\,n\log_2 n+O(n)$ for the minimum size $S(n)$.

| Construction | Year | $c$ |
| --- | ---: | ---: |
| [Totomanov, entropy budgets in subtrees](https://github.com/sortforge/sortforge/blob/bcede3c534afaa8d2ba72cc9ba6fb08fbc5594ea/paper/subtree_budget.pdf) | 2026 | 7.324475 |
| [Totomanov, first-layer image collisions](https://github.com/sortforge/sortforge/blob/bcede3c534afaa8d2ba72cc9ba6fb08fbc5594ea/paper/image_collision.pdf) | 2026 | 6.927805 |
| [Theorem 1.1](paper/main.pdf) | 2026 | **6.67** |

The proof accounts for inputs that share an image through three layers of comparisons. Some individually possible reversals conflict. Maximizing agreement with random preferences gives a valid weight for each realization. At the third layer, choosing a representative rules out two more kinds of reversals on each side. These savings pay for a potential that depends on the recent low and high exits along a path.

The number of comparisons along a path can vary. The stopping decision uses only the fixed path history, so the result is one comparator list for all inputs. The proof then transfers a cover at a single sufficiently large width to a sorter at every width, including the cost of padding. No practical improvement at a particular small width or optimality of the coefficient is claimed.

## Verify the arithmetic

Use Bash, Python 3, XZ Utils, GNU coreutils and GCC with C++17, OpenMP and signed 128-bit integer support. Run from this directory.

```sh
sha256sum -c SHA256SUMS
bash verify/run.sh --smoke
OMP_NUM_THREADS=10 bash verify/run.sh
```

The smoke test checks one inexpensive job. The full check covers 1,205 pairs of an initial slab and a history state, each with both orientations. Its final lines should be

```text
1205 slabs 2200567064 cells 43701684832 planes 246379013934 samples
ALL SLABS VERIFIED
```

The 4,032,000 integer table entries are a witness for the numerical inequality. The verifier checks closed rectangles with directed rounding and splits any undecided rectangle into two closed halves. A separate [rational check](verify/constants.py) verifies the final coefficient. The numerical search that produced the entries is unnecessary for reproduction. On one local run the full arithmetic check took about 79 minutes with ten threads and about 37 MiB of resident memory. A separate build and replay with six threads took 156 minutes and peaked at 157 MiB including compilation. Allow additional disk space for the decompressed data and compilation. Times vary with the machine.

### Second calculation

The supplementary [55-bit checker](verify/second/second.hpp) takes the subdivisions, successful trial multipliers and candidate price allowances from the first program. It rechecks coverage, verifies the allowances and recomputes the inequalities with its own parser, interpolation and directed integer arithmetic. It shares the underlying estimates with the first program. The [relay](verify/second/relay.py) instruments a temporary source copy, so no large proof trace is needed. Appendix A explains both algorithms.

```sh
bash verify/second/run.sh --smoke
OMP_NUM_THREADS=12 bash verify/second/run.sh
```

The full command checks both orientations in every job. It should report `Rechecked 21849308330 rectangle witnesses` in addition to the counts above. Each witness pays for one group of twelve parent rows over a whole rectangle. Failed guesses made by the first program need no validation. A run in 1,205 separate jobs with ten workers took about 161 minutes. From a clean copy the full command above took 2 h 11 min 48 s with twelve threads and peaked at 168 MiB including compilation. Both runs reproduced all three counts for each job. The smoke command only checks job 1204.

## Formal scope

The [Lean development](lean/README.md) uses Lean 4.37.0 without any external packages. Its main theorem [`VariableTree.Analysis.all_widths_of_grid`](lean/Lift/GridBound.lean) is **conditional on the existence of price rows** satisfying the [numerical inequalities](lean/Lift/Grid.lean) in the density and split parameter. The hypothesis contains no assumption about wiring, network size or probability estimates.

The kernel checks the joint moment, logarithmic bounds, simultaneous choice of the matching tree, change of units, rounding of prices, choice of the cut, cost, legal wiring, transfer to every width and the zero–one principle. An [alternative implication](lean/Lift/BoxBound.lean) reduces the result to a finite price table and trees of [endpoint tests](lean/Lift/BoxProof.lean). The kernel checks the extension from those endpoints to the interior of the rectangles and the [eight-term integer recurrence](lean/Lift/RatioRound.lean) used near zero. Appendix B.8 describes further kernel checks of the integer recurrences for logarithms and exponentials at both precisions. The existence of successful numerical certificates is established externally by Appendix A. Lean does not load the table or replay the billions of checks. There is no unconditional Lean claim.

```sh
(cd lean && LEAN_NUM_THREADS=4 bash verify.sh --fresh)
```

## Build and license

Use `bash paper/build.sh` with pdfLaTeX, Latin Modern, microtype, TikZ, AMS and booktabs. The bibliography is in the TeX source.

The compression and transfer framework is due to Anton Totomanov. The repository license is Apache-2.0. Adapted Lean files retain their [MIT notice](lean/THIRD_PARTY.md).

