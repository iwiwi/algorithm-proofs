# Comparison sorting with polynomially sublinear excess

**Deterministic comparison sorting takes at most $\log_2(n!)+o(n)$ comparisons in the worst case.** The proof gives a fixed power saving for every input size.

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Lean statements and proofs](lean/Sorting/Live/Theorem.lean) · [Verification guide](lean/README.md#verify)

## Problem and result

There are $n$ distinct labeled items in an unknown strict total order. Each query compares two labels. The next pair may depend on earlier answers. A single finite tree, chosen before seeing the order, must output the sorted permutation on every input. Only comparisons count. Computation and storage are unrestricted.

Write $S(n)$ for the minimum worst-case comparison count. A tree must distinguish $n!$ orders, so it needs height at least $\lceil\log_2(n!)\rceil$. With $C=2^{34\cdot10^{34}}+6$ the result is

$$
0\le D(n)=S(n)-\lceil\log_2(n!)\rceil\le C n^{1-1/40022}.
$$

Dividing the upper bound by $n$ gives $C n^{-1/40022}\to 0$. The tree bound actually uses the **unrounded** logarithm.

**Uniform batch insertion.** Given the order on any specified $k$ labels, one can insert $j$ additional labels with height at most

$$
\log_2\!\left(\frac{(k+j)!}{k!}\right)+Cj^{1-1/40022}.
$$

The same constant works for every $k,j\ge 0$, however long the initial chain is. Taking $k=0$ recovers sorting. The constant is far too large for practical estimates. The proof leaves logarithmic and bounded excess open.

## Reading the proof

Independent binary searches can lose nearly a comparison each to rounding. The construction keeps an interval of possible insertion positions for each waiting label. Comparing unresolved labels in pairs can give one of them an integer budget for finishing. If useful pairs are scarce, the cost analysis charges the shortage against savings made during the searches that prepared them. All bounds hold on every feasible path.

The sorted chain grows as soon as labels are ready. An insertion can enlarge the search intervals of nearby labels. Giving priority to the shortest eligible groups bounds how many such intervals each insertion can disturb. This is the step that lets the cost estimate survive repeated insertions.

| Where to look | What it covers |
| --- | --- |
| [Main paper](paper/main.pdf) ([source](paper/main.tex)) | Sections 1–9 derive the bound from two local estimates. Section 10 and the following pages explain how the estimates are supplied. |
| [Pooling guide](paper/pooling.pdf) ([source](paper/pooling.tex)) | Small allowances, endpoint tournaments, matching and shared pivots. Its continuous estimates illustrate a variant of the finite Lean construction. |
| [Uniform guide](paper/uniform.pdf) ([source](paper/uniform.tex)) | The other local estimate, especially Sections 2 and 6–23. |
| [Tree model](lean/Sorting/Problem.lean) and [optimal cost](lean/Sorting/Optimal.lean) | Permutation output, height, correctness for all injective inputs and the connection to worst-case cost. |
| [Local problem](lean/Sorting/Live/Single.lean) and [both proved estimates](lean/Sorting/Live/Supply.lean) | `Sorting.Live.Single`, its discrete simulation, `cheap` and `steady`. |
| [Growing chain](lean/Sorting/Live/Loop.lean) and [bound](lean/Sorting/Live/Bound.lean) | The algorithm, its budget and `Sorting.Live.excess` for [the rounded excess](lean/Sorting/Insertion.lean#L143). |
| [Sorting](lean/Sorting/Live/Theorem.lean#L19) and [insertion](lean/Sorting/Live/Theorem.lean#L26) | `ComparisonSorting.live_bound` and `ComparisonSorting.live_insertion` use the same [explicit constant](lean/Sorting/Live/Size.lean). |

The Lean proof covers the full power bound, including both local constructions. The papers guide the reader through the argument. Their expository variants and wording are outside the scope of Lean checking. Prior work on overlapping intervals includes [D. Taranovsky’s comparison-sorting notes](https://taranovsky.github.io/ComparisonSorting.html).

## Reproduce the checks

Run from this directory. The [paper build](paper/build.sh) uses Bash and pdfLaTeX with Latin Modern, AMS packages, booktabs, microtype, xcolor, fancyhdr, geometry, TikZ and hyperref. Each document is compiled twice.

```sh
./paper/build.sh
```

For the proof, install Git and elan. Lake uses [Lean 4.37.0](lean/lean-toolchain) and [pinned dependencies](lean/lake-manifest.json). The first build needs network access. The cache download below is optional.

```sh
cd lean
sha256sum -c SHA256SUMS
lake exe cache get Mathlib.Algebra.BigOperators.Field \
  Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Data.Fintype.Perm \
  Mathlib.Data.Nat.Log Mathlib.Order.Interval.Finset.Fin \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.GCongr \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
./verify.sh
```

[verify.sh](lean/verify.sh) builds the library and runs the [axiom audit](lean/Audit.lean). The archived run checked 6,610 safe, total project declarations and found only `propext`, `Classical.choice` and `Quot.sound`. The archived kernel replays and statement comparisons reported acceptance. See the [Lean guide](lean/README.md) for scope and commands, including the optional [Linux replay](lean/recheck.sh). No separate numerical certificate is required.

For this publication the archived source hashes were checked and the documents rebuilt. The reported proof checks come from the archived runs. Mechanical verification leaves the interpretation of the formal statements and the paper for human review.

## Contributions

The human requester posed the problem, specified the model and targets, requested Lean checking, and directed the scope and publication. OpenAI’s Codex developed the argument, wrote the exposition and Lean proofs, ran checks and prepared this package. No independent human review or endorsement is claimed.
