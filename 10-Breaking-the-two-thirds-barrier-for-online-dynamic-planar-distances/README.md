# Breaking the $n^{2/3}$ barrier for online dynamic planar distances

[![Hexagon: 2612.05990v1](https://img.shields.io/badge/Hexagon-2612.05990v1-4F46A5)](https://hexagonmath.org/2612.05990v1)

**An exact online distance query takes $\widetilde O(n^{15/23})$ worst-case time.** In any prefix with $j$ weight assignments, their total time is $\widetilde O(n^{24/23}+j n^{15/23})$. The first term is a one-time credit in addition to polynomial preprocessing. Peak space is polynomial. One assignment can cost up to $\widetilde O(n^{17/23})$.

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Lean theorem](lean/Planar/HMain.lean) · [Formal statement](lean/Challenge.lean) · [Solution](lean/Solution.lean) · [Verification guide](lean/README.md)

## Result

The graph is a fixed embedded planar digraph with $n$ vertices and $O(n)$ arcs. Lengths are nonnegative polynomially bounded integers. Assignments may increase, decrease or preserve a length. A query asks for the distance from one specified vertex to another, including infinity if no walk exists. Each request can depend on all earlier answers.

$\widetilde O$ hides polylogarithmic factors in $n$.

| Method | Allowed updates | Update time | Query time |
| :--- | :--- | :--- | :--- |
| [Fakcharoenphol and Rao (2001), §3.5](https://theory.cpe.ku.ac.th/~jittat/papers/negcycle.pdf) | Online weight changes<br>Positive weights | $\widetilde O(n^{2/3})$<br>amortized | $\widetilde O(n^{2/3})$<br>amortized |
| [Klein (2005)](https://dl.acm.org/doi/10.5555/1070432.1070454), [construction in §4](https://arxiv.org/pdf/1807.05968v3#page=9) | Online weight changes<br>Nonnegative weights | $\widetilde O(n^{2/3})$<br>worst case | $\widetilde O(n^{2/3})$<br>worst case |
| [Gawrychowski and Karczmarz (2016), Cor. 4](https://arxiv.org/pdf/1602.07013v2#page=26) | Edge insertions and deletions | $\widetilde O(n^{2/3})$<br>amortized | $\widetilde O(n^{2/3})$<br>amortized |
| [Das et al. (2022), arXiv Thm. 2.1](https://arxiv.org/pdf/2606.01809v1) | Offline weight changes<br>Schedule known in advance | $\widetilde O(\sqrt n)$<br>worst case | $\widetilde O(\sqrt n)$<br>worst case |
| [Das et al. (2022), arXiv Thm. 2.1](https://arxiv.org/pdf/2606.01809v1) | Online weight decreases only | $\widetilde O(\sqrt n)$<br>worst case | $\widetilde O(\sqrt n)$<br>worst case |
| **[This work, Theorem 1.1](paper/main.pdf)** | **Online weight increases and decreases**<br>Nonnegative integer weights | **$\widetilde O(n^{15/23})$**<br>amortized | **$\widetilde O(n^{15/23})$**<br>worst case |

**Update guarantee.** For $j\ge n^{9/23}$ updates, the total update time is $\widetilde O(j n^{15/23})$ even including the one-time term. A single update can take $\widetilde O(n^{17/23})$ time. Preprocessing is separate.

The amortized update and worst-case query exponents improve on the classical balance by $2/3-15/23=1/69$. The classical method has near-linear preprocessing and space and a better worst-case update bound.

## Proof idea

Repair one level of a separator hierarchy. Group consecutive sources on a face. Targets with the same difference of distances from the two extreme sources share a first meeting of shortest paths. A test certifies when the entire group can use this meeting. Keeping a quota of explicit vectors for each difference bounds the losses on an increase. A restricted shortest-path search recovers missing entries.

Each piece keeps both the current lengths and their maxima since its last restart. Only the maxima need the increasing-weight repair. To recover a current distance, consider the first edited arc on a shortest path. Its prefix still has the private prices and its suffix uses current prices. This works through repeated reversals without knowing the next edit.

## Verify

Run in this directory with the [pinned Lean toolchain](lean/lean-toolchain), Python 3.10 or later, Bash, diff and GNU coreutils.

```sh
sha256sum --quiet -c SHA256SUMS
bash lean/verify.sh --full
bash verification/test.sh
```

[`Planar.SCPU.Heap.exact_distances`](lean/Planar/HMain.lean) proves the result for a uniform finite random-access heap with logarithmic address widths, charged integer arithmetic and reference-count collection. The program is fixed before the input size and the requests. The theorem covers every legal prefix. It makes no claim about compilation to a flat instruction set. The [comparison theorem](lean/Solution.lean) has the full type of the [standalone statement](lean/Challenge.lean). The statement file alone has one intentional proof placeholder. The [Lean guide](lean/README.md) explains the input encoding, exact cost model, kernel replay and separate component tests.

## Build and license

Run `bash paper/build.sh` with pdfLaTeX, Latin Modern, microtype, AMS, mathtools, booktabs and hyperref. The bibliography is in the TeX source.

See the repository’s root `LICENSE` file for the Apache License 2.0.
