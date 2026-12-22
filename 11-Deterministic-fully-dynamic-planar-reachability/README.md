# Fully dynamic planar reachability in deterministic $\widetilde O(n^{5/8})$ time

[![Hexagon: 2612.05991v1](https://img.shields.io/badge/Hexagon-2612.05991v1-4F46A5)](https://hexagonmath.org/2612.05991v1)

**A deterministic data structure answers exact online reachability queries in $\widetilde O(n^{5/8})$ worst-case time and supports arc updates in $\widetilde O(n^{5/8})$ amortized time.** Initialization and peak space are near-linear. The embedding may change. No drawing is supplied.

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Lean theorem](lean/Reach/Problem.lean) · [Formal statement](lean/Challenge.lean) · [Verification guide](lean/README.md)

## Result

Fix $n$ labeled vertices and start with a list of distinct arcs. Insertions set an ordered pair and deletions clear it. Loops, opposite arcs and repeated writes are allowed. The simple undirected support must be planar initially and after each edit. A query asks whether there is a directed walk from one given vertex to another. The empty walk counts. Each command may depend on earlier answers.

The table gives online bounds for general planarity-preserving updates. Each time bound applies to an amortized update and to an individual query. The tilde suppresses powers of $\log(n+2)$.

| Method | Update and query time |
| :--- | ---: |
| [Subramanian (1993)](https://doi.org/10.1007/3-540-57273-2_72) | $O(n^{2/3}\log n)$ |
| [Karczmarz and Włodarczyk (2026)](https://arxiv.org/abs/2610.13473v1), Monte Carlo | $\widetilde O(n^{73/110})$ |
| **[This work, Theorem 1.1](paper/main.pdf)** | **$\widetilde O(n^{5/8})$** |

Subramanian gives worst-case deletion, linear space and $O(n\log n)$ construction in [Theorem 3 of the thesis](https://cs.brown.edu/media/filer_public/28/b1/28b1f599-42f1-4e73-8621-37957476b35b/subramanian.pdf#page=34). The 2026 online algorithm initializes each phase in near-linear time. The exponent comes from [Section 7.4, equation (7)](https://arxiv.org/pdf/2610.13473v1). Their offline algorithm uses the future operations. The square-root bound of [Diks and Sankowski (2007)](https://doi.org/10.1007/978-3-540-75520-3_53) is for plane graphs with insertions specifying a common face.

## Proof idea

Draw the graph at the start of a phase. As soon as an ordered pair is edited, disable its old direction in this snapshot. Keep the latest insertions separately. Even an insertion across two different faces needs only an extra arc at query time.

Divide the snapshot into regions. A boundary summary records reachability and a parity bit that distinguishes the two copies of a lifted boundary. This lets a parent rebuild its summary from its children. A second index connects recently mentioned vertices to the boundary. A query temporarily adds its endpoints to this index, searches a small graph assembled from the summaries and live insertions, then restores the previous state.

After about $n^{3/8}$ edits, rebuild from the current arc list. A single edit can take near-linear time. The bound on the total edit time holds for every prefix, independently of how many queries it contains.

## Lean verification

[Reach.Model.verified_planar](lean/Reach/Problem.lean) proves correctness, time and peak word usage for two fixed word RAM programs. It includes finding the drawing, locating changes, recompression, rebuilding and temporary storage. A [second specification](lean/Challenge.lean) uses excluded minors and a bounded interpreter. Its [proof](lean/Solution.lean) follows from the main theorem.

The [Comparator configuration](lean/comparator.json) selects `ContractAudit.checked`. Its [statement](lean/Challenge.lean) imports only Std. The proof imports the reachability library and is checked separately. See the [verification metadata](lean/formalization.yaml).

From this directory, with Lean 4.35.0-rc2, Python 3.12 and NetworkX 3.5, run

```sh
sha256sum --quiet -c SHA256SUMS
bash lean/verify.sh --full
bash verification/test.sh
```

The [guide](lean/README.md) describes kernel replay, independent graph checks and the longer exhaustive test. The executable tests check answers. The time and space bounds concern the formal RAM programs.

## Build and license

Run `bash paper/build.sh` with pdfLaTeX, Latin Modern, geometry, microtype, AMS, booktabs, array and hyperref. The bibliography is in the TeX source.

See the repository’s [Apache License 2.0](../LICENSE).
