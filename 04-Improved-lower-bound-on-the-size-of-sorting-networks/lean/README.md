# The lower bound in Lean

[Challenge](Challenge.lean) · [Proved statements](Coord/Bound.lean) · [Axiom audit](Audit.lean) · [Metadata](formalization.yaml) · [Paper](../paper/main.pdf)

This project uses Lean 4.37.0 with no external packages. The [library](Coord.lean) proves both statements in the Challenge. The mathematical argument, including the numerical certificates used by Lean, is checked by the kernel. The Python program in the parent directory gives a separate way to verify local inequalities in the paper.

## What is proved

For each width `n`, the network in the [model](Coord/Network.lean) is a list fixed before the binary input. A gate takes a minimum and maximum at the two indicated ports. We allow either orientation. An equal-port gate costs one and does nothing. A network is required to sort all Boolean vectors, a necessary condition on a sorting network for arbitrary keys.

* `Coordinated.lower_bound` gives a **single natural number** $C$ such that for every $n,m$ with $2^m\le n$ and every sorter with $s$ gates, $569mn\le 400s+Cn$. Every positive $n$ admits $m=\lfloor\log_2n\rfloor$. Thus $s\ge1.4225\,n\log_2 n-(C+569)n/400$. The premise excludes $n=0$. It permits $n=1$ and $m=0$.
* `Coordinated.many_disagreements` gives a **single threshold** $n_0$. At every $n\ge n_0$, for each sorter there is one input on which the number $c$ of gates comparing unequal bits satisfies $400c\ge569n$. Both orders of unlike bits count. The word can depend on the entire list.

The proofs use one very large fixed path capacity and a fixed upper bound on the change of a marginal. The paper also obtains a coefficient of $1.42260$ with a larger error term by varying the parameters. That refinement is outside these two formal statements.

## Reading the proof

1. [Scan](Coord/Scan.lean) applies local rules to the given list. [Pieces](Coord/Pieces.lean) assigns common coordinates to connected groups of size at most $10^{11}$, after identifying compulsory pairs. [Orders](Coord/Orders.lean) specifies demands that can be passed back together. [Supply](Coord/Supply.lean) separates the coordinates available in advance from the fresh ones.
2. [Reach](Coord/Reach.lean) is the central invariant. For every seed and every **simultaneously legal** setting of the boundary there is an input producing precisely that setting with enough comparisons of unlike bits. For the same construction, the expected credit inequality holds for every allowed tilt and set of pins. [Guard](Coord/Guard.lean) evaluates the older function at all assignments to a small set of guard bits. [Conditional](Coord/Conditional.lean) handles a threshold that was fresh when it was created. [Track](Coord/Track.lean) propagates the invariant.
3. [Polygon](Coord/Polygon.lean), [Ranges](Coord/Ranges/) and [Pool](Coord/Pool.lean) certify the common concave polygon and its two-input inequality. [Cells](Coord/Cells.lean) reduces further tests to corners using separate concavity, with [integer arithmetic](Coord/Integer.lean) and [23 certificates](Coord/Local/). All data are ordinary Lean source. These proofs work with rational numbers and bounded rounding errors.
4. [Budget](Coord/Budget.lean) bounds the sum of changes in expected credits. [Terminal](Coord/Terminal.lean) bounds the credit left in sorted outputs. In [Bound](Coord/Bound.lean) the theorem `Coordinated.funded` supplies the coordinated family of runs required by [Reduction](Coord/Reduction.lean). In particular the input and output functions are chosen **before** the law.
5. [Pinning](Coord/SplitPricePinning.lean) controls the variance of the output weight. Sorted words have Hamming distance equal to their difference in weight in absolute value. The proof in `Reduction` uses two copies, bounds the residual credit and selects one seed attaining at least the required number of comparisons. Finally [Prune](Coord/Prune.lean) separates the equal-bit classes into two smaller sorters. The total cost of stopping early at small widths is linear.

A concrete threshold used by the proof is $n_0=10^{33}(934\cdot10^{20})(dB)^2$, where $d=10^{45}$ and $B=(10^{12})^{2d}$. The proof uses $C=569n_0$. These symbolic numbers illustrate why this bound has no useful implication for small instances.

## Verify locally

With the pinned toolchain installed, run here in a clean copy. Bash and Python 3 are used by the reporting script.

```sh
LEAN_NUM_THREADS=4 bash verify.sh --fresh
```

This builds `Coord`, checks the output of `#print axioms` for both results and the coordinated-run lemma against `propext`, `Classical.choice` and `Quot.sound`, then replays `Coord.Bound` with `leanchecker --fresh`. Omitting `--fresh` skips the additional replay. The underlying commands are

```sh
lake build Coord
lake env lean Audit.lean
lake env leanchecker --fresh Coord.Bound
```

### Statement comparison

The independent [Challenge](Challenge.lean) imports no project code. It states the model in full and has two intentional `sorry` holes. The proof library imports neither the Challenge nor any of its placeholders. [Comparator](comparator.json) selects `Coord.Bound` and both theorem names.

On a host with bubblewrap and unprivileged user namespaces, use a **separate clean copy**, before creating `.lake`, for

```sh
lake comparator --paranoid --json
```

The two statements can also be checked by exporting exactly their dependencies after the ordinary build.

```sh
out=$(mktemp -d)
lake env leanexport Coord.Bound -- Coordinated.lower_bound Coordinated.many_disagreements > "$out/solution.ndjson"
con-ron --verified --jobs=3 "$out/solution.ndjson"
```

A clean build and fresh replay took about 17 minutes with four threads and less than 1.7 GiB of resident memory on one machine. The independent replay above accepted 10,618 declarations. A local paranoid Comparator run with sandboxing disabled took about 68 minutes and peaked at about 17.2 GiB. Keep temporary exports outside the source distribution.

## Sources and license

The [manuscript](../paper/main.tex) and Lean development were prepared together. Kahalé et al. supplied the first-difference approach. The proof extends [Anton Totomanov’s 2026 method](https://hexagonmath.org/2612.02378v2) and adapts parts of [his Lean development](THIRD_PARTY.md), including its probability estimates and spline machinery. The new parts include the shared guards, responses to dependent functions, extra promise types and their joint accounting. The comparison concerns the cited bounds. Priority remains unverified.

The repository license is Apache-2.0. Reused material retains its [MIT notice](THIRD_PARTY.md).
