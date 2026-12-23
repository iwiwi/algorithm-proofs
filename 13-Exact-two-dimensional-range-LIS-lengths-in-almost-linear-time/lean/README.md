# Two-dimensional range LIS in Lean

[Independent statements](Challenge.lean) · [Proved statements](Solution.lean) · [Axiom audit](Audit.lean) · [Comparator](comparator.json) · [Metadata](formalization.yaml) · [Paper](../paper/main.pdf)

Lean 4.37.0 and its standard library suffice. The [Lake manifest](lake-manifest.json) has no external packages. The proof constructs finite programs and bounds their executions on an explicitly specified word RAM.

## The eight statements

The definitions in [Challenge.lean](Challenge.lean#L43) use a permutation of $1,\ldots,n$ and closed integer rectangles inside that grid. The points carry their original one-based indices. An admissible sublist stays inside the rectangle and has strictly increasing values. `Exact` requires both a sublist of the given length and an upper bound for every such sublist. Empty intersections have answer zero. At $n=0$ the empty batch is legal and there is no legal individual question.

Write $H=1+\lfloor\log_2(n+1)\rfloor$, $L=1+\lfloor\log_2(H+1)\rfloor$, $J=1+\lfloor\log_2(L+1)\rfloor$.

| Theorem in namespace `RangeLIS` | Guarantee |
| --- | --- |
| [`range_lis`](Solution.lean#L19) | A single cold run on at most $n$ questions returns the lengths in order. The total charge is $O(nH^8 2^{\lfloor\sqrt{2H}\rfloor})$. |
| [`static_range_lis`](Solution.lean#L68) | For each growing [setting](Challenge.lean#L91), a pair of programs implements Table 3 or its iterated variant in Section 6.2. Setup receives no rectangles. Each lookup consumes just four endpoints. |
| [`accelerated_range_lis`](Solution.lean#L107) | The index of Proposition 7.2 uses comparisons on ranked strings. With the star schedule it takes $O(H\log^\ast n)$ per query. |
| [`packet_range_lis`](Solution.lean#L192) | The two-moment construction in Proposition 9.4 gives $O(\log^\ast n)$ per query for the star schedule. The regular schedule gives $O(LJ^5)$. Both include restoration. |
| [`constant_range_lis`](Solution.lean#L208) | For any fixed integer $d\ge 1$, setup takes $O_d(n^{1+1/d})$ time and words. A query takes $O_d(1)$ time. |
| [`reporting_range_lis`](Solution.lean#L293) | The two-moment schedules with output. The star schedule takes $O(\log^\ast n+k)$ per question, returning the length $k$ and emitting $k$ values. |
| [`output_linear_range_lis`](Solution.lean#L309) | Setup as in `constant_range_lis` and $O_d(1+k)$ per question, including the values. |
| [`range_lis_space`](Solution.lean#L349) | The same offline time as `range_lis`, with $O(n\log^3 n)$ peak words, including storage of the input and ordered answers. |

The first four results, the sixth and the eighth use fixed programs, word-width offsets and reserves chosen **before** the power $d$ and the data. For every natural $d$ there is a positive $D$ such that the $d$th power of the batch or setup charge is at most $D(n+1)^{d+1}$. For example $d=4$ gives $O(n^{5/4})$. The static query bound excluding output raised to $d$ is at most $D(n+1)$ for the ordinary settings, $D(H+2)^{d+1}$ for the accelerated search, and $D(L+2)^{d+1}$ for the two-moment one. The latter also has an explicit eventual $o(H)$ bound. The two fixed-exponent results permit choosing programs as a function of the requested power. All bounds are deterministic and all setup charges cover peak words.

The [schedules](Challenge.lean#L66) control the number $m$ of groups of heights, with $m=J$ for `regular`. The `star` schedule uses a slower growing $m$ chosen by iterating the bit length of one plus the current value, starting at $H$ and stopping at three or below. The `limited` schedule caps $J$ at a fixed power of two. The public factors in [Challenge](Challenge.lean#L91) give the integer formulas, including the logarithmic and subexponential factors.

## Cost and uniformity

[One step](Challenge.lean#L361) changes a program counter, two stacks and a data state. `Halts` iterates this partial function exactly. Each result requires a halting run and then quantifies over every halting run. There are no time bounds or validity conditions to be supplied by a caller. The input tape gives $n$, the question count, the permutation and the rectangles. The batch emits in order, so the last output is at the head of the final stack.

- [`Safe`](Challenge.lean#L528) bounds simultaneous storage at every prefix of a run. It checks data widths, program locations, allocated rows, saved edits and the incremental space bound. A word has $2(K+cH+4)$ bits with a fixed $K$. Statements four through seven use $c=104$ and the others use $c=2$. The proved peak charge is less than the number of distinct words.
- [`cost`](Challenge.lean#L559) charges the code mass and $(32+B)(n+1+j)$ for $j$ transitions and row width $B$. This covers input, output, stacks and initialization. The instructions operate on words, including multiplication, division, remainder and truncated subtraction. Overflow of a binary result stops progress.
- [`IndexLaw`](Challenge.lean#L633) adds a reserve to the setup transition count before charging for storage. Every later run fits this same budget. Its charge, including undo, is bounded by $32(1+\mathrm{reserve})$. The reserve is an upper bound in the theorem. Neither program reads it.
- [Restoration](Challenge.lean#L501) needs eleven saved words and at most one edit to undo per transition. The old arrays remain intact up to these edits. The equality with the original prepared state is what allows arbitrary adaptive query sequences without an amortization argument.
- [`ReportingLaw`](Challenge.lean#L660) adds $384(n+1)$ reserved transitions at setup. A question may take $384(k+1)$ extra transitions to emit $k$ values, before undo. [`Reports`](Challenge.lean#L653) proves they come from one attaining sublist in order. This uniquely determines the points. A separate inverse array would suffice to translate those values to indices.
- [`SweepLaw`](Challenge.lean#L608) charges the slab controller of Section 13. Each cold call covers word instructions and a linear allowance for copying, result placement and permanent arrays. Each full scan has its own linear charge. The controller is specified directly by the scans, calls and writes. It is separate from the worker instruction tree. The initial cold call returns the width $D$. Each call, including that first one, costs its word charge plus $256(n+1)$. The $1+\lfloor n/D\rfloor$ full scans each cost another $256(n+1)$. Time sums these charges even when one slab gets every question. Peak space is the largest call charge, which includes room for the controller. Section 13 gives the array implementation and justifies the allowances. The trace of all jobs is a mathematical record and need never be retained.

The constants are large. These are asymptotic bounds for a fixed permutation. Updates, weights, colors and the enumeration examples in the appendix are outside the compared statements.

## Reading the proof

| Part of the proof | Modules and entry points |
| --- | --- |
| Specification and sharing | [Problem](RangeLIS/Problem.lean), [Source](RangeLIS/Source.lean) and [Shared](RangeLIS/Shared.lean). `Run` executes memoized calls. The proofs charge for first evaluations and establish which calls really are available after setup. |
| Profiles and cuts | [Scores](RangeLIS/Scores.lean) proves `exact_box` and `padded_valley`. [Tables](RangeLIS/Tables.lean) proves the splice. [Histories](RangeLIS/Histories.lean) constructs persistent versions. |
| Search | [Activity](RangeLIS/Activity.lean) proves `cannot_skip` and computes the interval of active rows. [Guides](RangeLIS/Guides.lean) proves `CompareJumps.aim` and `Guide.solves`. [Contests](RangeLIS/Contests.lean) instantiates the score and bounds the recursion. |
| Construction and pricing | [Assembly](RangeLIS/Assembly.lean) proves `compile_work` and `decode_best`. [Shelves](RangeLIS/Shelves.lean) charges for first-letter groups. [Algorithms](RangeLIS/Algorithms.lean) gives `all_execution` and `index_execution`. [Bounds](RangeLIS/Bounds.lean) sums the costs. |
| Faster comparisons | [Ranking](RangeLIS/Ranking.lean), [Intervals](RangeLIS/Intervals.lean) and [Books](RangeLIS/Books.lean) build ranks for intervals of jump strings. [Fringes](RangeLIS/Fringes.lean) and [Witnesses](RangeLIS/Witnesses.lean) enumerate the relevant cells and strings. |
| Faster index | [Accelerate](RangeLIS/Accelerate.lean) checks the comparison against a stack of suffix replacements. [FastIndex](RangeLIS/FastIndex.lean) proves `Fast.executions`. [FastBounds](RangeLIS/FastBounds.lean) bounds the factors and word width. |
| Simultaneous comparisons | [Partitions](RangeLIS/Partitions.lean), [Packets](RangeLIS/Packets.lean) and [Thresholds](RangeLIS/Thresholds.lean) prove the partial ranks, `momentUnique` and the collision recursion. |
| Windows | [Windows](RangeLIS/Windows.lean) proves `zoomRun`. [Panels](RangeLIS/Panels.lean) proves `turnEither`. [Rows](RangeLIS/Rows.lean) and [Slots](RangeLIS/Slots.lean) construct the rows and samples. |
| Two-moment index | [Routes](RangeLIS/Routes.lean) prepares prefix reads and restrictions. [BandRecovery](RangeLIS/BandRecovery.lean) proves `restore_band`. [Inventory](RangeLIS/Inventory.lean) and [Dispatch](RangeLIS/Dispatch.lean) enumerate the joint comparison lists. |
| Lookup and costs | [Race](RangeLIS/Race.lean) includes the cut finder and tournament. [Execution](RangeLIS/Execution.lean) proves `Blocks.executions`. [Ledger](RangeLIS/Ledger.lean) and [Address](RangeLIS/Address.lean) bound the setup work, power growth and address widths. |
| Chain recovery | [Strings](RangeLIS/Strings.lean) proves how tagged cap trees spell chains. [Catalog](RangeLIS/Catalog.lean) prepares first-letter groups with tags. [Selection](RangeLIS/Selection.lean) proves the choice of split and `Report.reportingRuns`. [RecoveryCost](RangeLIS/RecoveryCost.lean) proves `CPU.sendAskRun`, the service law and the costs with output. |
| Smaller offline workspace | [Slabs](RangeLIS/Slabs.lean) proves `workerExecution` for a width request or one group of questions and derives the smaller local charge. [Peak](RangeLIS/Peak.lean) proves exact coverage, order restoration and `Slab.sweep`. |
| Word implementation | [WordMachine](RangeLIS/WordMachine.lean) and [WordProof](RangeLIS/WordProof.lean) connect program execution to single steps. [Radix](RangeLIS/Radix.lean) and [Memory](RangeLIS/Memory.lean) implement exact directories and pair identifiers. [Translation](RangeLIS/Translation.lean) proves the compiler simulation. |
| External interfaces | [WordInput](RangeLIS/WordInput.lean) includes conversion in both directions. [Service](RangeLIS/Service.lean) proves the address bounds, `Halts.recover` and `service`. [Solution](Solution.lean) instantiates the eight claims. |

## Verify

Use a clean copy and the [pinned toolchain](lean-toolchain). From this directory run

```sh
LEAN_NUM_THREADS=2 bash verify.sh --fresh
```

[verify.sh](verify.sh) uses Bash and Python 3.10 or later. The independent Challenge imports only `Std` and has eight intentional `sorry` placeholders. Its eight warnings are expected. The solution and all its project imports have complete proofs and never import the Challenge. To inspect individual stages use

```sh
lake build
lake build Challenge
python3 -B audit.py
lake env lean Audit.lean
lake env leanchecker -v RangeLIS Solution
lake env leanchecker -v --fresh Solution
```

[audit.py](audit.py) reads the compiler's module headers, checks the import closure, line counts, statement text and model declaration text, and checks the output of [Audit.lean](Audit.lean). Each public theorem uses exactly `propext`, `Classical.choice` and `Quot.sound`. The default script includes module replay. With `--fresh` it adds fresh replay and exports the solution for a separate `con-ron --verified` check.

### Comparator

To compare the *elaborated* statements on a system supporting Bubblewrap with user namespaces, use a separate clean copy of this directory before creating `.lake`.

```sh
LEAN_NUM_THREADS=2 lake comparator --paranoid --json
```

The local check used the explicit unsandboxed Comparator option on inspected sources because user namespaces were unavailable. It accepted the eight theorems with Lean default, Lean paranoid, con-ron, con-leche, lean4lean and Nanoda. A local check gives no hosted preflight, editorial decision or registration.

From the project root, check the distributed files with `sha256sum -c SHA256SUMS`. See the [independent experiments](../verification/README.md) for the small-instance interpreters.

## Provenance

The [paper](../paper/main.tex) and this formalization were developed together. The first-letter sweep adapts ideas from Sections 3 and 4 of the December 2026 manuscript *Fully dynamic longest increasing subsequences with near-square-root update time*. The new problem uses two interval restrictions on a fixed sequence. The proofs here derive all required profile facts from the sublist definition. The main new steps are the activity and direction tests, construction of shared guides, decreasing strides and simultaneous comparisons using partial ranks and their two moments.

The [metadata](formalization.yaml) describes the sources, related formalization, human direction and AI involvement. OpenAI Codex developed the construction, proof, manuscript and experiments. Takuya Akiba is the author and responsible maintainer. No independent human review, approval or priority determination is claimed. The project uses the [Apache-2.0 license](../LICENSE).
