# Exact two-dimensional range LIS lengths in almost-linear time

[![Hexagon: 2612.06589v1](https://img.shields.io/badge/Hexagon-2612.06589v1-4F46A5)](https://hexagonmath.org/2612.06589v1)

**For a permutation of length $n$, the exact LIS lengths in $n$ closed rectangles take $n^{1+o(1)}$ deterministic total time, including preprocessing.** A static index with the same asymptotic construction time and space answers each rectangle in $O(\log^\ast n)$ worst-case time.

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Lean theorem](lean/Solution.lean#L19) · [Challenge](lean/Challenge.lean) · [Verification guide](lean/README.md#verify)

## Result

The points are $(i,A[i])$ for $1\le i\le n$. A rectangle $[l,r]\times[a,b]$ keeps the positions from $l$ through $r$ with values from $a$ through $b$. Return the longest strictly increasing subsequence length in index order, or zero for an empty intersection. For example, on $(3,4,11,12,1,5,8,9,10,7,2,6)$ the rectangle $[5,11]\times[1,8]$ has length three, attained by $(1,5,7)$.

The [batch program](lean/Solution.lean#L19) handles up to $n$ rectangles in $O(n\log^8 n\,2^{\sqrt{2\log_2 n}})$ worst-case time and words. This is $O(n^{1+\delta})$ for every fixed $\delta>0$. The [offline variant](lean/Solution.lean#L349) achieves the same time with $O(n\log^3 n)$ peak words.

The [static programs](lean/Solution.lean#L68) prepare the index before any endpoints are known. The [two-moment index](lean/Solution.lean#L192) supports any number of adaptive questions. For each fixed integer $d\ge 1$, [constant query time](lean/Solution.lean#L208) is possible with $O_d(n^{1+1/d})$ preprocessing time and words.

The [reporting programs](lean/Solution.lean#L293) return the length $k$ and emit one optimal chain in order. This takes $O(\log^\ast n+k)$ worst-case time with almost-linear preprocessing and $O_d(1+k)$ with $O_d(n^{1+1/d})$ preprocessing.

## Comparison

Here $T$ denotes the sum of the $n$ answer lengths. A full-grid query repeated on an increasing permutation gives $T=n^2$.

| Work | Task | Total time |
| --- | --- | --- |
| [Karthik C. S. and Rahul, Theorem 1](https://doi.org/10.4230/LIPIcs.ITCS.2026.87) | Reporting, randomized | $\widetilde O(n^{3/2})+O(T)$ |
| [di Gravina and Di Gregorio, Theorem 2.1](https://arxiv.org/abs/2611.40031v1) | Reporting, deterministic | $O((n+T)\log^3 n)$ |
| [Their Theorem 5.2](https://arxiv.org/abs/2611.40031v1), one color and unit weights | Length, deterministic | $\widetilde O(n^{3/2})$ |
| **This work** | Length, deterministic | $n^{1+o(1)}$ |

The reporting frontier in Theorem 2.1 visits intermediate lengths before tracing a chain. Our length bounds are independent of $T$. The one-dimensional problem only filters indices. This result allows both filters and concerns unweighted, uncolored queries on a fixed permutation.

## Idea

At a cut between positions, try splitting a chain at value $t$. Add the best left score ending at most at $t$ and the best right score starting above $t$. Many left endpoints give identical strings of score increments on a value interval. Each distinct string at that location needs only one search structure.

A block of splits wins somewhere on an interval of right prefix lengths. A winner from the last such row guides earlier searches. Comparing two strings of increments at their first mismatch leaves at most two recursive calls across a group of tree levels. Decreasing the group sizes toward the root pays for building the search structures from smaller ones. This works even for thin rectangles or queries that all use the same cut.

For faster queries we compare a whole group of possible boundaries together. Two query vectors of partial ranks can exchange order at most once. Their sum and first moment identify each vector exactly, so we can prepare the comparisons without enumerating every vector of ranks.

## Verification

The [Lean development](lean/README.md) proves exact answers, termination, time, peak storage and restoration of the prepared state on a word RAM. Section 13 reduces the offline workspace by grouping left endpoints and reusing memory. Its [controller](lean/Challenge.lean#L608) specifies scans, grouping and output placement with explicit linear charges around the worker’s word instructions. Two further statements cover the reporting extension in Section 12. Constants are large. The [independent tests](verification/README.md) compare against filtering followed by quadratic dynamic programming.

With Lean 4.37.0, Bash, Python 3.10 or later, GNU Coreutils and pdfLaTeX installed, run from this directory

```sh
sha256sum -c SHA256SUMS
(cd lean && bash verify.sh --fresh)
bash verification/test.sh
bash paper/build.sh
```

The PDF uses Latin Modern, AMS, mathtools, geometry, booktabs, microtype and hyperref. The build fixes the source date and suppresses variable metadata. Identical PDF bytes require matching TeX binaries, packages and fonts. The included build used pdfTeX 1.40.25 from TeX Live 2023.

[License](LICENSE) · [Sources, credits and AI involvement](lean/formalization.yaml)
