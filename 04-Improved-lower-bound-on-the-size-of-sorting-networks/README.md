# An improved lower bound on the size of sorting networks

[![Palomar: registered v1](https://img.shields.io/badge/Palomar-registered%20v1-22863a)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000071&version=1)
[![Hexagon: 2612.05440v2](https://img.shields.io/badge/Hexagon-2612.05440v2-4F46A5)](https://hexagonmath.org/2612.05440v2)

**Every sorting network on $n$ inputs has at least $1.4225\,n\log_2 n-O(n)$ comparators.** One constant in the error term works for every positive width. The proof allows arbitrary depth.

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Lean guide](lean/README.md) · [Formal statements](lean/Challenge.lean) · [Proved theorems](lean/Coord/Bound.lean) · [Exact local verifier](verify/check.py)

## Result

The network is a fixed list. A comparator on $i<j$ puts the smaller key at $i$ and the larger at $j$. Write $S(n)$ for the minimum length of a list that sorts every input. The following bounds have the form $S(n)\ge c\,n\log_2 n-E(n)$.

| Lower bound | $c$ | $E(n)$ |
| --- | ---: | --- |
| Counting permutations | 1 | $O(n)$ |
| [Kahalé et al. (1995)](https://doi.org/10.1145/225058.225178) | 1.12 | $o(n\log n)$ |
| [Sergeev (2025)](https://igorssergeev.github.io/papers/S-lectures_eng_050325.pdf#page=37) | $25/22 \approx 1.1364$ | $o(n\log n)$ |
| [Totomanov (2026)](https://hexagonmath.org/2612.02378v2) | 1.4 | $O(n)$ |
| [Theorem 1.1](paper/main.pdf), proved in Lean | **1.4225** | $O(n)$ |
| Theorem 1.1, further estimate in the paper | 1.42260 | $O(n(\ln n)^{2/3})$ |

Sergeev proved the $25/22$ bound in Corollary 3.13 using a quartic potential. On [page 49](https://igorssergeev.github.io/papers/S-lectures_eng_050325.pdf#page=49) he also gives a degree-six polynomial and states, without proof, that it yields a coefficient greater than $1.215$.

A comparison of different bits counts even if the bits were in order. For all sufficiently large $n$, every binary sorter admits **one input** on which at least $569n/400$ gates compare different bits. Applying this to successively finer classes of equal prefixes pays for each gate at most once. The proof extends Totomanov’s method of deferring the choice of some comparator outputs. We coordinate the bits controlling these choices at distant gates and bound how often one coordinate can affect the cost of a change of measure.

The linear remainder uses $1.42260-1.4225=1/10000$ of slack in the single-input estimate. The sharper coefficient with the larger error is outside the Lean claims. The constants give no useful new numerical lower bound at small widths.

## Verify

Run in this directory with Python 3.9 or later and the Lean toolchain pinned in [lean-toolchain](lean/lean-toolchain).

```sh
sha256sum -c SHA256SUMS
python3 -I -S verify/check.py
(cd lean && LEAN_NUM_THREADS=4 bash verify.sh --fresh)
```

The Python program uses only the standard library. It reads the [response table](cert/responses.txt), constructs and verifies a polygon with 1,987 knots, and checks the local inequalities using integers and fractions. Its last line should be `OK at V = 7113/5000`. The paper explains the reduction to these tests and the passage from local estimates to a single run.

The Lean proof has its own checked certificates and does not use the Python program. The project has no external packages. The two advertised theorems are `Coordinated.lower_bound` and `Coordinated.many_disagreements`. The [Lean guide](lean/README.md) explains the quantifiers, the proof differences and separate statement comparison. The two intentional holes in the [Challenge](lean/Challenge.lean) are outside the proofs.

## Build and license

Run `bash paper/build.sh` with pdfLaTeX, Latin Modern, microtype, TikZ, AMS and booktabs. The bibliography is included in the source.

The new material is covered by the repository’s Apache-2.0 license. See the MIT notices for the [numerical verifier](THIRD_PARTY.md) and [Lean sources](lean/THIRD_PARTY.md).
