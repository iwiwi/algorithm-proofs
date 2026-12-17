# Worst-case comparison sorting in Lean

The theorem [ComparisonSorting.live_bound](Sorting/Live/Theorem.lean) produces a single
tree for each input size, with

    height ≤ log₂(n!) + C n^(1 − 1/40022)

for all natural n. The bound uses the unrounded logarithm.
The same C works for inserting j labels with a given order on the other
k labels, with main term log₂((j+k)!/k!) and error C j^(1 − 1/40022).
C is far too large for a practical estimate. This proves a fixed power
saving. Logarithmic and constant excess remain open here.

This standalone project pins Lean 4.37.0 and Mathlib.
The accompanying PDF manuscripts are reader guides. Some arguments and
parameter choices in the formal development differ from their paper variants.

## What the formal problem says

* [Problem.lean](Sorting/Problem.lean) defines a comparison tree with two
  distinct labels in every test and an output permutation at every leaf.
  `Sorts` quantifies over all linearly ordered types in the given universe
  and every injective assignment. Height includes unreachable branches.
* [Optimal.lean](Sorting/Optimal.lean) verifies the connection with the
  optimum worst-case cost on valid inputs. [Insertion.lean](Sorting/Insertion.lean)
  defines `S` and the rounded excess `D`.
* [Certificate.lean](Sorting/Certificate.lean) gives the transcript
  formulation in terms of ranks and bits. Each bit comes from comparing
  two distinct labels, chosen using only the prefix of earlier bits.
  The bit strings separate all injective rank assignments.
* `FiniteSorting.live_solution` uses just built-in Lean types. For a fixed
  C and every n there exists such a code of length h satisfying
  (h − m)^40022 ≤ C^40022 n^40021 for every m with n! ≤ 2^m.
  Subtraction here is natural subtraction. Using the least m gives
  precisely the desired bound on excess over the ceiling.
* [Solver.lean](Sorting/Solver.lean) constructs an optimal tree by exhaustive
  search and verifies its correctness. Run `lake env lean Demo.lean` after
  building for small examples. The analytic proof does not use these examples.

## The growing chain argument

* The precise constant in [Bound.lean](Sorting/Live/Bound.lean) is
  C = 2^(34 × 10^34) + 6. It is defined through
  [Size.lean](Sorting/Live/Size.lean). `Sorting.Live.excess`
  gives the inequality for D and `ExactSorting.live_bound` applies
  it to the executable tree constructor.
* [Board.lean](Sorting/Live/Board.lean), [Count.lean](Sorting/Live/Count.lean)
  and [Advance.lean](Sorting/Live/Advance.lean) limit the number of
  pending searches affected by any insertion.
  [Update.lean](Sorting/Live/Update.lean) and [Loop.lean](Sorting/Live/Loop.lean)
  use the priority of short intervals to maintain the bound.
* [Supply.lean](Sorting/Live/Supply.lean) supplies the two local comparison
  constructions. The second uses [Steady.lean](Sorting/Steady.lean).
  [Balance.lean](Sorting/Live/Balance.lean) and [Rates.lean](Sorting/Live/Rates.lean)
  change the exponent of the price as the length falls.
  [Adapter.lean](Sorting/Live/Adapter.lean) discharges the hypotheses of
  the loop. [Schedule.lean](Sorting/Live/Schedule.lean) and
  [Bound.lean](Sorting/Live/Bound.lean) handle all n.

## Local construction

The main small-price construction is in [Sorting/Pooling](Sorting/Pooling).

1. [Produce.lean](Sorting/Pooling/Produce.lean) reduces a local round to
   matching pairs or saving enough on the preparatory steps.
   [Try.lean](Sorting/Pooling/Try.lean) and [Settle.lean](Sorting/Pooling/Settle.lean)
   verify the saving on each pair.
2. [Price.lean](Sorting/Pooling/Price.lean) through
   [RoundTrip.lean](Sorting/Pooling/RoundTrip.lean) track shortages
   of useful intervals and charge the comparison work on every path.
3. [CDeliver.lean](Sorting/Pooling/CDeliver.lean) supplies endpoints
   using comparison tournaments. [Profiles.lean](Sorting/Pooling/Profiles.lean)
   gives a finite counting argument for folding lengths by powers of two.
4. [Compensate.lean](Sorting/Pooling/Compensate.lean) justifies the shared
   pivot calculation. [Six.lean](Sorting/Pooling/Six.lean) composes six passes.
   [Convert.lean](Sorting/Pooling/Convert.lean) turns the nominal supply
   and the final shortage into an actual matching.
5. [Run.lean](Sorting/Pooling/Run.lean) executes the program.
   [Growth.lean](Sorting/Pooling/Growth.lean) and
   [Budget.lean](Sorting/Pooling/Budget.lean) verify explicit parameters.
   [Full.lean](Sorting/Pooling/Full.lean) proves the complete local theorem
   and a fixed-chain version of the sorting and insertion bounds.

The [uniform result](Sorting/Solution.lean) with C = 1 and exponent
saving 10^(−36) is also present. The [mesh bound](Sorting/Pooling/Seven.lean)
retains C = 1 and slightly improves that exponent saving to nearly 7.5 × 10^(−36).

## Statement comparison

The [Palomar Challenge](Challenge.lean) imports only Mathlib. It repeats
the comparison model from [Problem.lean](Sorting/Problem.lean) and the
statement of [ComparisonSorting.live_solution](Sorting/Live/Theorem.lean).
The constant is chosen before the size, and the tree before the input.
The height bound implies the same upper bound on excess over the ceiling
because rounding the logarithm up only decreases excess.

[Comparator](comparator.json) checks that single statement against the
proof in `Sorting.Live.Theorem`. The sole `sorry` is the intentional proof
hole in the independently compiled Challenge. The proof library never
imports it. Batch insertion and the other results described here are
outside this comparison. See [formalization.yaml](formalization.yaml)
for provenance, human and AI roles, and the scope of review.

On Linux with bubblewrap and unprivileged user namespaces, run
`lake comparator --paranoid --json` here in a fresh checkout **before**
creating a local `.lake` directory. The [manual workflow](../../.github/workflows/palomar-comparison-sorting.yml)
runs Palomar's full mechanical preflight on the selected commit. A passing
run alone confers no registration or editorial approval.

## Verify

Run these inside this directory with elan and Git. The first command
is optional and downloads prebuilt library dependencies. The project pins
Lean and Mathlib with `lean-toolchain` and `lake-manifest.json`.

```sh
lake exe cache get Mathlib.Algebra.BigOperators.Field \
  Mathlib.Analysis.SpecialFunctions.Log.Base Mathlib.Data.Fintype.Perm \
  Mathlib.Data.Nat.Log Mathlib.Order.Interval.Finset.Fin \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.GCongr \
  Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
./verify.sh
```

[Audit.lean](Audit.lean) prints the theorem types and checks the axiom
dependencies of all safe, total project declarations, including private
helpers. The permitted axioms are `propext`, `Classical.choice` and
`Quot.sound`. No new axioms, admitted lemmas or native evaluation
oracles are used in the project proofs.

On Linux with bubblewrap and user namespaces, run these after the build.

```sh
./recheck.sh
lake env lean -s 65536 --run Export.lean > sorting.ndjson
lake check --from-export=sorting.ndjson --paranoid --json
```

The first replay selects the main theorems. The second exports every safe,
total project declaration, including results outside the main proof. Both
include transitive dependencies. These replays trust the export step to
match the sources.

## What was checked previously

The archived build and audit checked 6,610 safe, total project declarations.
The archived selected and whole-project replays both reported acceptance.
The modes were Lean default, Lean paranoid, Lean4Lean, Nanoda, con-ron and
con-leche. These checks share an export format. The historical Comparator
runs also accepted the finite statement and the two decision-tree targets
against separately compiled specifications prepared in the same work.

[SHA256SUMS](SHA256SUMS) covers the current sources and configuration. Run
`sha256sum -c SHA256SUMS` here to check all 296 entries, including the
toolchain pin, dependency manifest and scripts. The four helper scripts now use Lean modules. The audit and trace explicitly
load private declarations. The proof library is unchanged. The original build reports,
exports and separate reference trees are omitted. The commands above reproduce
the build, axiom audit and kernel replays directly from source. To inspect
the dependencies of the main theorem, use `lake env lean -s 65536 Trace.lean`.
