# Algorithm proofs

[![49 inputs passing through 18 layers of a sorting network](https://iwiwi.github.io/algorithm-proofs/sorting-networks/cover.png)](https://iwiwi.github.io/algorithm-proofs/)

### 01　[Comparison sorting with polynomially sublinear excess](01-Comparison-sorting-with-polynomially-sublinear-excess/)

**[Hexagon](https://hexagonmath.org/2612.04591v1)** · **[Palomar](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000013&version=1)** · [PDF](01-Comparison-sorting-with-polynomially-sublinear-excess/paper/main.pdf) · [Visualization](https://iwiwi.github.io/algorithm-proofs/comparison-sorting/) · [Lean proof](01-Comparison-sorting-with-polynomially-sublinear-excess/lean/Sorting/Live/Theorem.lean)

For distinct keys, the worst-case comparison count is at most log₂(n!) + O(n<sup>1−1/40022</sup>).

**Date:** 17 Dec 2026

**Verification:** The full theorem is proved in Lean.

### 02　[Smaller sorting networks for 23 input sizes](02-Smaller-sorting-networks-for-23-input-sizes/)

**[Hexagon](https://hexagonmath.org/2612.05751v1)** · [PDF](02-Smaller-sorting-networks-for-23-input-sizes/paper/main.pdf) · [Visualization](https://iwiwi.github.io/algorithm-proofs/sorting-networks/) · [Finite checks](02-Smaller-sorting-networks-for-23-input-sizes/verify/finite.py) · [Replay](02-Smaller-sorting-networks-for-23-input-sizes/verify/replay.py)

We reduce the comparator count at 23 sizes from 100 to 524,288 inputs. At 128 inputs, it drops from 1,405 to 1,403.

**Date:** 20 Dec 2026

**Verification:** The proof combines structural arguments, finite checks and gate-by-gate replay.

### 03　[Shallower sorting networks for 35, 36, 45, and 49 inputs](03-Shallower-sorting-networks-for-35-36-45-and-49-inputs/)

**[Hexagon](https://hexagonmath.org/2612.05752v1)** · [PDF](03-Shallower-sorting-networks-for-35-36-45-and-49-inputs/paper/main.pdf) · [Visualization](https://iwiwi.github.io/algorithm-proofs/sorting-networks/) · [BDD](03-Shallower-sorting-networks-for-35-36-45-and-49-inputs/verify/bdd.py) · [Independent check](03-Shallower-sorting-networks-for-35-36-45-and-49-inputs/verify/images.py)

Each network saves one layer. The four depths are 15, 15, 17 and 18, respectively.

**Date:** 20 Dec 2026

**Verification:** Two independent checkers cover all binary inputs using BDDs and reachable output sets.

### 04　[An improved lower bound on the size of sorting networks](04-Improved-lower-bound-on-the-size-of-sorting-networks/)

**[Hexagon](https://hexagonmath.org/2612.05440v2)** · **[Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000071&version=1)** · [PDF](04-Improved-lower-bound-on-the-size-of-sorting-networks/paper/main.pdf) · [Visualization](https://iwiwi.github.io/algorithm-proofs/lower/) · [Lean proof](04-Improved-lower-bound-on-the-size-of-sorting-networks/lean/Coord/Bound.lean)

The lower bound on the leading coefficient of n log₂ n rises from 1.4 to **1.4225**.

**Date:** 20 Dec 2026

**Verification:** The full theorem is proved in Lean.

### 05　[An improved upper bound on the size of sorting networks](05-Improved-upper-bound-on-the-size-of-sorting-networks/)

**[Hexagon](https://hexagonmath.org/2612.05442v1)** · [PDF](05-Improved-upper-bound-on-the-size-of-sorting-networks/paper/main.pdf) · [Visualization](https://iwiwi.github.io/algorithm-proofs/upper/) · [Conditional Lean](05-Improved-upper-bound-on-the-size-of-sorting-networks/lean/Lift/GridBound.lean) · [Interval checks](05-Improved-upper-bound-on-the-size-of-sorting-networks/verify/walk.cpp)

The upper bound on the leading coefficient of n log₂ n falls from 6.927805 to **6.67**.

**Date:** 20 Dec 2026

**Verification:** Lean proves a conditional bound. Separate interval checks verify its numerical hypothesis.

### 06　[Optimal Shellsort gap sequences for 48 to 74 keys](06-Optimal-Shellsort-gap-sequences-for-48-to-74-keys/)

**[Hexagon](https://hexagonmath.org/2612.05750v1)** · [PDF](06-Optimal-Shellsort-gap-sequences-for-48-to-74-keys/paper/main.pdf) · [Visualization](https://iwiwi.github.io/algorithm-proofs/shell/) · [Lean (48)](06-Optimal-Shellsort-gap-sequences-for-48-to-74-keys/lean/Solution.lean) · [Certificate checks (48–74)](06-Optimal-Shellsort-gap-sequences-for-48-to-74-keys/verification/README.md) · [Zenodo](https://doi.org/10.5281/zenodo.25436472)

We find all 53 optimal reduced gap sequences across 27 sizes. At 64 keys, four sequences tie at 631 comparisons.

**Date:** 20 Dec 2026

**Verification:** Lean proves optimality for 48 keys. Computational proofs cover all 27 sizes.

### 07　[Exact dynamic interval scheduling with polylogarithmic update time](07-Exact-dynamic-interval-scheduling-with-polylogarithmic-update-time/)

**[Hexagon](https://hexagonmath.org/2612.05435v1)** · [PDF](07-Exact-dynamic-interval-scheduling-with-polylogarithmic-update-time/paper/main.pdf) · [Visualization](https://iwiwi.github.io/algorithm-proofs/interval-scheduling/) · [Lean proof](07-Exact-dynamic-interval-scheduling-with-polylogarithmic-update-time/lean/Interval/CensusTheorem.lean)

With capacity $n$, we maintain the maximum number of pairwise disjoint intervals in **$O(\log^3 n)$ amortized time per insertion or deletion** and $O(n)$ words.

**Date:** 20 Dec 2026

**Verification:** The full theorem is proved in Lean.

### 08　[Fully dynamic longest increasing subsequences with near-square-root update time](08-Fully-dynamic-longest-increasing-subsequences-with-near-square-root-update-time/)

**[Hexagon](https://hexagonmath.org/2612.05433v1)** · [PDF](08-Fully-dynamic-longest-increasing-subsequences-with-near-square-root-update-time/paper/main.pdf) · [Visualization](https://iwiwi.github.io/algorithm-proofs/dynamic-lis/) · [Lean proof](08-Fully-dynamic-longest-increasing-subsequences-with-near-square-root-update-time/lean/DynamicLIS/RamMain.lean)

For capacity $n\ge 2$, each insertion, deletion or substitution returns the exact length of a longest strictly increasing subsequence in **$O(\sqrt{n}\log^2 n)$ deterministic worst-case time**.

**Date:** 20 Dec 2026

**Verification:** The full theorem is proved in Lean.

### 09　[Faster range mode queries in linear space](09-Faster-range-mode-queries-in-linear-space/)

**[Hexagon](https://hexagonmath.org/2612.05441v1)** · [PDF](09-Faster-range-mode-queries-in-linear-space/paper/main.pdf) · [Visualization](https://iwiwi.github.io/algorithm-proofs/range-mode/) · [Lean proof](09-Faster-range-mode-queries-in-linear-space/lean/RangeMode/AgRangeMode.lean)

For a static array of $n$ word keys, a linear-space index returns a most frequent key in any nonempty range in **$O(\sqrt{n\log\log n}/\log^2 n)$ worst-case time**.

**Date:** 20 Dec 2026

**Verification:** The full theorem is proved in Lean.

### 10　[Breaking the <i>n</i><sup>2/3</sup> barrier for online dynamic planar distances](10-Breaking-the-two-thirds-barrier-for-online-dynamic-planar-distances/)

**[Hexagon](https://hexagonmath.org/2612.05990v1)** · [PDF](10-Breaking-the-two-thirds-barrier-for-online-dynamic-planar-distances/paper/main.pdf) · [Lean proof](10-Breaking-the-two-thirds-barrier-for-online-dynamic-planar-distances/lean/Planar/HMain.lean)

In a fixed sparse embedded planar digraph with nonnegative polynomially bounded integer edge weights, exact distance queries take **$\widetilde O(n^{15/23})$ worst-case time**. The first $j$ online weight updates take **$\widetilde O(n^{24/23}+j n^{15/23})$ total time** in a finite random-access heap model, in addition to polynomial preprocessing.

**Date:** 22 Dec 2026

**Verification:** The full theorem is proved in Lean.

### 11　[Fully dynamic planar reachability in deterministic Õ(<i>n</i><sup>5/8</sup>) time](11-Deterministic-fully-dynamic-planar-reachability/)

**[Hexagon](https://hexagonmath.org/2612.05991v1)** · [PDF](11-Deterministic-fully-dynamic-planar-reachability/paper/main.pdf) · [Lean proof](11-Deterministic-fully-dynamic-planar-reachability/lean/Reach/Problem.lean)

Under planarity-preserving arc insertions and deletions, we maintain exact directed reachability in **$\widetilde O(n^{5/8})$ amortized time per update and worst-case time per query**. The algorithm is deterministic and needs no embedding as input.

**Date:** 22 Dec 2026

**Verification:** The full theorem is proved in Lean.

### 12　[Polylogarithmic updates for two-machine interval scheduling](12-Polylogarithmic-updates-for-two-machine-interval-scheduling/)

**[Hexagon](https://hexagonmath.org/2612.06588v1)** · [PDF](12-Polylogarithmic-updates-for-two-machine-interval-scheduling/paper/main.pdf) · [Lean proof](12-Polylogarithmic-updates-for-two-machine-interval-scheduling/lean/Solution.lean)

With at most $n$ live intervals, we maintain the maximum number of intervals schedulable on two machines in **$O(\log^8 n)$ deterministic amortized time per insertion or deletion** at logarithmic arithmetic width. With quadratic bit charges, the bound is $O(\log^9 n)$.

**Date:** 23 Dec 2026

**Verification:** Lean proves the update, space and optimal listing bounds.

### 13　[Exact two-dimensional range LIS lengths in almost-linear time](13-Exact-two-dimensional-range-LIS-lengths-in-almost-linear-time/)

**[Hexagon](https://hexagonmath.org/2612.06589v1)** · [PDF](13-Exact-two-dimensional-range-LIS-lengths-in-almost-linear-time/paper/main.pdf) · [Lean proof](13-Exact-two-dimensional-range-LIS-lengths-in-almost-linear-time/lean/Solution.lean)

For a permutation of length $n$, we compute the exact LIS lengths in $n$ rectangles in **$n^{1+o(1)}$ deterministic total time** and $O(n\log^3 n)$ words. A separate static index answers each length query in $O(\log^\ast n)$ worst-case time after $n^{1+o(1)}$ preprocessing.

**Date:** 23 Dec 2026

**Verification:** Lean proves the batch, static query and output-sensitive reporting bounds.

### 14　[Counting inversions by packed Walsh transforms](14-Counting-inversions-by-packed-Walsh-transforms/)

**[Hexagon](https://hexagonmath.org/2612.06590v1)** · [PDF](14-Counting-inversions-by-packed-Walsh-transforms/paper/main.pdf) · [Lean proof](14-Counting-inversions-by-packed-Walsh-transforms/lean/Fast/Main.lean)

A deterministic word RAM counts inversions in **$n\sqrt{\log n}\,(\log\log n)^{-1/4}2^{O((\log\log\log\log n)^2)}$ worst-case time** and linear space, including preprocessing. Within the same total time, it can count the larger keys to the left of every position.

**Date:** 23 Dec 2026

**Verification:** Lean proves correctness and resource bounds for the word RAM programs.

### 15　[Exact planar diameter below the three-halves exponent](15-Exact-planar-diameter-below-the-three-halves-exponent/)

**[Hexagon](https://hexagonmath.org/2612.06591v1)** · [PDF](15-Exact-planar-diameter-below-the-three-halves-exponent/paper/main.pdf) · [Lean proof](15-Exact-planar-diameter-below-the-three-halves-exponent/lean/Solution.lean)

Given a planar embedding of a connected simple unweighted graph, we compute its exact diameter and every vertex’s eccentricity in **$O(n^{3/2-1/2176})$ deterministic worst-case time**.

**Date:** 23 Dec 2026

**Verification:** Lean proves correctness and operation counts on an exact integer machine. The paper gives the word RAM simulation and space analysis.

### 16　[Faster min-sum subset convolution by sharing rows](16-Faster-min-sum-subset-convolution-by-sharing-rows/)

**[Hexagon](https://hexagonmath.org/2612.06592v1)** · [PDF](16-Faster-min-sum-subset-convolution-by-sharing-rows/paper/main.pdf) · [Lean proof](16-Faster-min-sum-subset-convolution-by-sharing-rows/lean/Solution.lean)

For two tables of signed integers, we compute all $2^n$ minima and the smallest minimizing submask for each in **$O^\ast(2.80873497^n)$ deterministic worst-case time** and $O^\ast(2.57998897^n)$ peak space.

**Date:** 23 Dec 2026

**Verification:** Lean proves correctness, work and space bounds in the record model. The paper gives the bit-level simulation.
