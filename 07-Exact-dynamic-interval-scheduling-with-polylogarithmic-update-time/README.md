# Exact dynamic interval scheduling with polylogarithmic update time

[![Hexagon: 2612.05435v1](https://img.shields.io/badge/Hexagon-2612.05435v1-4F46A5)](https://hexagonmath.org/2612.05435v1)

**We maintain the exact maximum number of disjoint intervals in amortized $O(\log^3 n)$ time per edit and $O(n)$ words.** The algorithm is deterministic and online. It returns the answer after each change. A separate read takes $O(1)$ time.

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Lean theorem](lean/Interval/CensusTheorem.lean) · [Independent statement](lean/Challenge.lean#L952) · [Solution](lean/Solution.lean#L111) · [Verification guide](lean/README.md) · [Replay](verify/replay.sh)

## Result

Start with $m$ intervals on one machine and fix a capacity $n\ge 1$ with $m\le n$. The answer is the maximum number of pairwise disjoint live intervals. Initialization and every update return this count, including zero for an empty collection.

| Operation or resource | Bound in [Theorem 1.1](paper/main.pdf) |
| --- | --- |
| Initialize with $m$ intervals | $O((m+1)\log n)$ worst case |
| Insert an interval | **$O(\log^3 n)$ amortized** |
| Delete by handle | **$O(\log^3 n)$ amortized** |
| Read the maximum count | **$O(1)$ worst case** |
| Peak space | **$O(n)$ words** |

Intervals are half-open $[\ell,r)$ with $\ell \lt r$. They may touch, nest or coincide. Insertion below capacity also returns a fresh handle. Deleting a live interval frees its handle for reuse.

For $T$ updates and $Q$ separate reads, the total time including initialization is $O((m+1)\log n+T\log^3 n+Q)$. We take $\log n$ to be at least one. Peak space includes temporary storage and both copies during reclamation. The comparison machine uses constant-size records, unit-cost comparisons of ordered keys, indexed arrays and arithmetic on $O(\log n)$-bit words.

### Comparison with earlier bounds

| Method | Update | Query |
| --- | --- | --- |
| [Gavryushkin et al. (2014)](https://arxiv.org/abs/1412.8005) | $O(\Delta\log^2 n)$ | Is $i$ chosen? $O(\log n)$ |
| [Gawrychowski and Pokorski (2022)](https://arxiv.org/pdf/2203.14310#page=4) | $\widetilde O(N^{1/3})$ | Count in $\widetilde O(N^{1/3})$ |
| **This work** | **$O(\log^3 n)$** | **Count in $O(1)$** |

The first row tests membership in a greedy schedule. Here $\Delta$ is the maximum number of intervals overlapping at a point. The other two rows give the size of an optimal schedule. All times in this table are amortized except for our worst-case read bound.

Gawrychowski and Pokorski count $N$ operations and suppress logarithmic factors. For a direct comparison, start empty, use distinct endpoints and take $n=T\ge 1$ with a query after every update. Then $N=2T$ and our total is $O(T\log^3 T)$.

## Proof idea

Scan in order of finish. A block maps each starting time to a count and a final finish. Such maps compose. If a deleted job was taken, every scan that took it had the same old final finish, since all those scans continued from that job. This lets us locate a region to repair without following each changed successor link.

We combine blocks in a balanced tree and keep several versions to absorb insertions. We store explicit runs only where a scan takes at least two jobs. The remaining cases use a search for the first feasible finish. A packing argument bounds the runs across versions. The proof also counts copies made before old records can be released.

## Verify

Run in this directory with Bash, Python 3.10 or later, GNU coreutils and [Lean 4.35.0-rc2](lean/lean-toolchain). No external Lean packages are required.

```sh
sha256sum -c SHA256SUMS
(cd lean && bash verify.sh --fresh)
bash verify/replay.sh
```

The [Lean proof](lean/Solution.lean) covers the online replies, optimality, work, peak space and disposal on the stated machine. The [guide](lean/README.md) explains the exact bounds, the primitive costs and the independent tests. The result concerns cardinality at fixed capacity. Individual edits may be expensive. Native execution time and memory use of the Lean interpreter lie outside the theorem.

## Build and license

Run `bash paper/build.sh` with pdfLaTeX, Latin Modern, microtype, AMS, mathtools, booktabs, geometry and hyperref. The bibliography is included in the source.

The repository’s [Apache-2.0 license](../LICENSE) applies.
