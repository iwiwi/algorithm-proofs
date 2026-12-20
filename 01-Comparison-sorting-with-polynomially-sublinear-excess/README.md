# Comparison sorting with polynomially sublinear excess

[![Palomar: registered v1](https://img.shields.io/badge/Palomar-registered%20v1-22863a)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000013&version=1)
[![Hexagon: 2612.04591v1](https://img.shields.io/badge/Hexagon-2612.04591v1-4F46A5)](https://hexagonmath.org/2612.04591v1)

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

## How the bounds evolved

The distinction is the **size of the additive error**. By Stirling’s formula the information bound itself is $n\log_2 n-(\log_2 e)n+O(\log n)$. Getting the leading term right can still leave a linear error. Sergeev’s group insertion achieved sublinear error. The result here gives a fixed power saving.

The table uses $\log_2(n!)$ as the baseline. Subtracting its ceiling changes the excess by less than one. Here $F(n)$ denotes the Ford–Johnson worst-case count.

| Date | Work | Worst-case guarantee and scope |
| --- | --- | --- |
| 1945 | [von Neumann’s merging method](https://doi.org/10.1145/356580.356581) | [Balanced mergesort](https://arxiv.org/abs/1702.08443) uses $nq-2^q+1$ comparisons in the worst case for $q=\lceil\log_2 n\rceil$, $n\ge1$. The excess is linear. |
| 1959 | [Ford and Johnson](https://doi.org/10.1080/00029890.1959.11989306) | Merge insertion uses $F(n)=\sum_{i=1}^n\lceil\log_2(3i/4)\rceil$. Its excess per label has asymptotic lower and upper limits of about 0.028 and 0.114 along different subsequences. |
| 1979–1985 | [Manacher](https://doi.org/10.1145/322139.322145), [Schulte Mönting](https://doi.org/10.1016/0304-3975%2881%2990003-7), [Bui and Thanh](https://doi.org/10.1007/BF01934989) | Strict improvements on $F(n)$ for infinitely many sizes. For example, $S(47)\le200$ while $F(47)=201$. |
| 1989 | [Manacher, Bui and Mai](https://doi.org/10.1145/62044.62049) | Combining sorting and merging beats $F(n)$ on a set of sizes of natural density one. This permits exceptional sizes. |
| 2020–2021 | [Sergeev, Theorem 3](https://eccc.weizmann.ac.il/report/2020/096/) ([journal version](https://doi.org/10.1134/S0965542521020111)) | Group insertion gives $O(n/(\log_2 n)^{1/5})$ excess for all sufficiently large $n$. |
| 2021 | [Taranovsky, §8.4](https://taranovsky.github.io/ComparisonSorting.html) | The online notes report $n2^{-\Omega(\sqrt{\log_2 n})}$ worst-case excess. Section 8.5 proposes a fixed-power construction. The separate average-case result does not bound the longest path. |
| 2026 | [Sager](https://www.alphaxiv.org/abs/2611.ford-johnson-sorting-comparisons.pdf) ([certificates](https://doi.org/10.5281/zenodo.23663357)) | Batch insertion gives $S(26)\le90$ and $S(46)\le194$, each one below $F(n)$. These are finite-size improvements. |
| 2026 | [This work, Theorem 1.1](paper/main.pdf) | **Excess at most $Cn^{1-1/40022}$ for every $n$**, with the same bound in the number of new items for insertion into any chain. |

Taranovsky dates his own sublinear construction to May 2020. Sergeev’s report appeared in June 2020. [Sergeev’s commentary](https://igorssergeev.github.io/#p38) raises a question about the detail of the online argument. The paper describes this overlap without assigning priority. The Lean proof uses neither account as a hypothesis.

For fixed $c>0$, the expression $n2^{-c\sqrt{\log_2 n}}$ is sublinear but eventually exceeds $Cn^{1-\varepsilon}$ for every fixed $\varepsilon>0$ and $C>0$. That is the distinction between the rates in the last asymptotic entries of the table. Section 1.2 of the [paper](paper/main.pdf#page=2) gives more context, including exact lower bounds and the distinction between merging two lists and inserting new labels.

## Reading the proof

Independent binary searches can lose nearly a comparison each to rounding. The construction keeps an interval of possible insertion positions for each waiting label. Comparing unresolved labels in pairs can give one of them an integer budget for finishing. If useful pairs are scarce, the cost analysis charges the shortage against savings made during the searches that prepared them. All bounds hold on every feasible path.

The sorted chain grows as soon as labels are ready. An insertion can enlarge the search intervals of nearby labels. Giving priority to the shortest eligible groups bounds how many such intervals each insertion can disturb. This is the step that lets the cost estimate survive repeated insertions.

| Where to look | What it covers |
| --- | --- |
| [Main paper](paper/main.pdf) ([source](paper/main.tex)) | Section 1 states the theorem and compares earlier bounds. Sections 2–4 prove the reduction, Section 5 explains the local estimates, and Section 6 maps the proof to Lean. |
| [Pooling guide](paper/pooling.pdf) ([source](paper/pooling.tex)) | Small allowances, endpoint tournaments, matching and shared pivots. Its continuous estimates illustrate a variant of the finite Lean construction. |
| [Uniform guide](paper/uniform.pdf) ([source](paper/uniform.tex)) | The other local estimate, especially Sections 3 and 7–24. |
| [Tree model](lean/Sorting/Problem.lean) and [optimal cost](lean/Sorting/Optimal.lean) | Permutation output, height, correctness for all injective inputs and the connection to worst-case cost. |
| [Local problem](lean/Sorting/Live/Single.lean) and [both proved estimates](lean/Sorting/Live/Supply.lean) | `Sorting.Live.Single`, its discrete simulation, `cheap` and `steady`. |
| [Growing chain](lean/Sorting/Live/Loop.lean) and [bound](lean/Sorting/Live/Bound.lean) | The algorithm, its budget and `Sorting.Live.excess` for [the rounded excess](lean/Sorting/Insertion.lean#L143). |
| [Sorting](lean/Sorting/Live/Theorem.lean#L19) and [insertion](lean/Sorting/Live/Theorem.lean#L26) | `ComparisonSorting.live_bound` and `ComparisonSorting.live_insertion` use the same [explicit constant](lean/Sorting/Live/Size.lean). |

The Lean proof covers the full power bound, including both local constructions. The expository variants in the guides are outside the scope of Lean checking. The local construction draws on Taranovsky’s ideas of overlapping intervals and biased cuts.

## Reproduce the checks

Run from this directory. The [paper build](paper/build.sh) uses Bash and pdfLaTeX with Latin Modern, AMS packages, booktabs, mathtools, microtype, geometry, TikZ and hyperref. Each document is compiled twice.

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

## Palomar verification

Palomar registered the sorting bound as **PALOMAR-2026-12-20-000013 v1**
at [commit `06613513`](https://github.com/iwiwi/algorithm-proofs/tree/06613513039a31efdceda39b2d30078463afa3c1/01-Comparison-sorting-with-polynomially-sublinear-excess).
[View the verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50053062567).

The [standalone Challenge](lean/Challenge.lean) states just the sorting bound.
The [configuration](lean/comparator.json) compares it with the proved
`ComparisonSorting.live_solution` in [Theorem.lean](lean/Sorting/Live/Theorem.lean).
See the [metadata](lean/formalization.yaml) and [comparison instructions](lean/README.md#statement-comparison).
The [manual workflow](../.github/workflows/palomar-comparison-sorting.yml) checks a specific commit.
It does not submit the project to the registry.

## Contributions

The human requester posed the problem, specified the model and targets, requested Lean checking, and directed the scope and publication. OpenAI’s Codex developed the argument, wrote the exposition and Lean proofs, ran checks and prepared this package. No independent human review or endorsement is claimed.

The project is distributed under the [Apache License 2.0](../LICENSE).
