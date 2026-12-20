# The all-width implication in Lean

[Exact hypothesis](Lift/Grid.lean) · [Proof of the reduction](Lift/Budget.lean) · [Main statement](Lift/GridBound.lean) · [Axiom audit](Audit.lean) · [Paper](../paper/main.pdf)

**This library proves a conditional theorem.** Appendix B.2 identifies the numerical hypothesis with a consequence of the external interval calculation in Appendix A. There is no assumption of a sorting network or of good wiring in the local test. The library alone does not certify the numerical estimate.

## Statement

`VariableTree.Analysis.all_widths_of_grid` in [GridBound.lean](Lift/GridBound.lean) assumes `∃ w T, Strip.Grid w T`. It concludes that there is one natural number $C$ such that for every positive $n$ there is a list $g$ with all of the following properties.

* Each pair $(i,j)$ lies in $0\le i<j<n$.
* For all natural numbers $m$ with $n\le 2^m$, the length satisfies $100|g|\le 667nm+Cn$.
* For every linearly ordered type and every assignment of keys the first $n$ entries are sorted by $g$. The list is fixed before the choice of keys. The extra coordinates of the stream are never addressed.

With $m=\lceil\log_2 n\rceil$ this gives $|g|\le 6.67\,n\log_2 n+(667+C)n/100$. The intermediate theorem `VariableTree.Analysis.upper_of_tables` in [Envelope.lean](Lift/Envelope.lean) uses a Boolean specification. The [model](Lift/SubQuadraticSort.lean) treats the minimum and maximum as AND and OR. The passage to arbitrary keys is proved by commuting all comparators with a threshold.

## What remains external

[Grid](Lift/Grid.lean) asks for price rows for the five histories and each positive rational density $p\le1/2$. Its `check` field requires the exchange inequalities of Appendix B.2 for each rational $0\le d\le p$. The [units](Lift/Tail.lean) include the relations $p\le 2P(p)$, $P(p)^4\le p^3$ and $D_\ast H=P$. Coefficients and mixing weights live in the Cauchy completion of the rationals.

The external work comprises the [interval calculation](../verify/walk.cpp) for Lemma 5.1 and the identification of its data with these hypotheses. No file contents or program verdicts enter Lean. The theorem `VariableTree.Analysis.SmallRatio.lower_ratio` in [RatioRound.lean](Lift/RatioRound.lean) proves the eight-term estimate used in the [second checker](../verify/second/second.hpp). It covers the integer recurrence with downward and upward rounding, clipping at zero and taking a lower argument on either ray. It uses mathematical integers. The two C++ programs and the full collection of interval decisions remain outside the kernel.

## From rectangle certificates

An alternative input to the proof is described in Appendix B.6. [Coverage](Lift/Coverage.lean) proves `all_widths_of_certificate`. It requires a price sheet, units and valid rectangle certificates in each of 240 intervals and a reciprocal tail, with both orientations and all five histories. It assumes no verdict about the network. The proof proceeds as follows.

* [Charts](Lift/Charts.lean) and [Partition](Lift/Partition.lean) cover any point and any one of the 280 price pairs by an accepted test. Both halves inherit all remaining pairs. A pruned orientation must be impossible.
* [Sheet](Lift/Sheet.lean) uses one common rational comparison for all twelve split prices. The hypothesis `AtPoint` requires the associated parent and child bounds at every point of the box. The [existence of the inverse entropy](Lift/PositiveInverse.lean) follows from positivity.
* [Divergence](Lift/Divergence.lean), [inward movement](Lift/Near.lean), [ray bounds](Lift/RayCost.lean), [the first term](Lift/FirstTerm.lean) and [IntervalCost](Lift/IntervalCost.lean) give the lower bound on relative entropy from endpoint bounds. [ParentPrice](Lift/ParentPrice.lean) derives the upper bound on the charge.
* [RayPrice](Lift/RayPrice.lean), [MixtureCost](Lift/MixtureCost.lean), [Allowance](Lift/Allowance.lean) and [Trial](Lift/Trial.lean) give the exchange inequalities, including a single exact mixing weight when each table entry uses the worse endpoint of its interval. [Decisions](Lift/Decisions.lean) derives `Grid`.

The existence of the trees with valid enclosures is still a hypothesis. No trace of the C++ verification enters this argument.

## From finite endpoint tests

The result `VariableTree.Analysis.all_widths_of_boxes` in [BoxBound](Lift/BoxBound.lean) assumes `∃ A, Nonempty (Boxes.Checks A)`. This is a separate, sufficient condition for the same conclusion. It reduces the box-wide hypotheses above to finite tests using rational arithmetic and logarithms at positive rational arguments. A [ticket](Lift/BoxProof.lean) is one accepted trial with enough endpoint estimates for its group of twelve prices. A tree records successful tests, skipped orientations and subdivisions. Appendix B.7 describes this version.

1. [Rational brackets](Lift/LogCut.lean) realize the [fractional powers](Lift/Scales.lean) defining the units. [Complement](Lift/Complement.lean) proves the decrease of $A(p)$ by tangents, and [Range](Lift/Range.lean) proves the bounds for $y$ and $p/H(p)$. The reciprocal chart is restricted to $x\ge65$ even where the outermost dyadic box extends beyond the chart.
2. [ParentEnds](Lift/ParentEnds.lean) and [Meter](Lift/Meter.lean) use the inward corner and the two endpoint values of the alternative numerator. [KidShape](Lift/KidShape.lean) and [Unfolded](Lift/Unfolded.lean) handle folding and the quadratic maximum for the child weights. [TwoEnds](Lift/TwoEnds.lean) and [EntropyFactor](Lift/EntropyFactor.lean) use a logarithm tangent to verify the lower bound for $F_i$ in the interior. [Conversions](Lift/Conversions.lean) applies these bounds.
3. [SamplingGrid](Lift/SamplingGrid.lean) and [SegmentBound](Lift/SegmentBound.lean) give the finite tests for an interpolated entry. [PriceData](Lift/PriceData.lean) and [ChildLines](Lift/ChildLines.lean) handle the parent and both child orientations. [KnotMix](Lift/KnotMix.lean) accounts for the common ray mixture and [SmallChild](Lift/SmallChild.lean) and [TailPick](Lift/TailPick.lean) prove the fee alternative. [QuotedTerms](Lift/QuotedTerms.lean) verifies the allowances including the constant cases.
4. [BoxProof](Lift/BoxProof.lean) turns these tests into a rectangle certificate for every history and orientation. The result is a proof of the implication, with no evaluation of the actual data in Lean. The streams of successful choices are rebuilt during the external replay.

## Arithmetic in Appendix B.8

[Subdivision](Lift/Mesh.lean) and [monomial increments](Lift/PowersStep.lean) give the bounds for the [logarithm](Lift/LogSeries.lean), the [small-density complement](Lift/BarSeries.lean) and the [exponential polynomial](Lift/Taylor.lean) with its [remainder](Lift/ExpSeries.lean). Starting with [directed rounding](Lift/FixedPoint.lean), the proofs track the integer recurrences for [logarithms](Lift/RoundedLog.lean), [exponentials](Lift/RoundedExp.lean) and the [complement](Lift/RoundedBar.lean). [UnitLogs](Lift/UnitLogs.lean) and [PowerSeries](Lift/PowerSeries.lean) include the enclosures for $\ln 2$ and fractional powers of two at both scales. These are proofs about formulas on mathematical integers. The machine ranges, correspondence with the C++ code and the actual table checks remain external.

## Proof guide

The formal conversion from `Grid` to [Tables](Lift/Planes.lean) at $R=2^{208}$ is `VariableTree.Analysis.Strip.tables_of_grid`. It handles [reflection](Lift/Orient.lean), [fees](Lift/Exchange.lean), [small densities](Lift/Tail.lean) and the [value inequality](Lift/Values.lean). The intermediate result `VariableTree.Analysis.all_widths` in [Envelope.lean](Lift/Envelope.lean) starts at these affine planes. The rest of the argument uses the following steps.

1. [Profiles](Lift/Profile.lean), [likelihoods](Lift/Likelihood.lean), [images](Lift/Images.lean) and [simultaneous choice](Lift/Simultaneous.lean) give one full tree in which every realized profile at every node has sufficient probability after counting distinct images at the frontier. A [binary charge](Lift/Bill.lean) for a split bounds its inverse probability. [Boundary.lean](Lift/Boundary.lean) eliminates all charges below the first three levels except the two totals.
2. [Preferences](Lift/Preference.lean), [compatible reversals](Lift/Compatible.lean), [third-layer restrictions](Lift/Third.lean) and [representatives](Lift/Representative.lean) prove a weighted bound for the number of different images. [Mass.lean](Lift/Mass.lean) combines them.
3. [Four colors](Lift/Colors.lean), [mark counts](Lift/WeightsByType.lean), [avoidance](Lift/Avoid.lean) and the [tilted joint moment](Lift/Tilt.lean) bound the two sides [separately](Lift/Separate.lean). The theorem `scalar_majorant` proves that the scalar expression dominates the true expectation. [Local.lean](Lift/Local.lean) uses a solution of the price inequalities to supply [one ready tree](Lift/Condition.lean).
4. [Logarithm bounds](Lift/Chord.lean), [quadratic estimates](Lift/Curvature.lean), the [joint cost](Lift/LogTilt.lean) and [bit charges](Lift/TestPay.lean) give the [resource inequalities](Lift/Budget.lean) in the local test. The [plane argument](Lift/Planes.lean) and [rounding](Lift/Round.lean) turn the two-variable hypothesis into the integer prices required by [LocalPrices](Lift/Local.lean). The implication is `VariableTree.Analysis.prices_of_tables`. The local test involves at most eight frontier counts, two child charges and one of five histories. It is proved uniformly, including missing levels and empty populations.
5. The [history increments](Lift/Weights.lean) are checked by [repeated squaring](Lift/Power.lean). The choice of where to [cut](Lift/Cut.lean) uses only the path. [Wiring](Lift/Wiring.lean) and the [cover proof](Lift/Cover.lean) give one legal compressor with quantitative bounds on cost, cover radius and log size.
6. [Prescribed families](Lift/PolarSweep.lean) and the [reserve transfer](Lift/ReserveLiftTransfer.lean) take this one width to all widths. [Theorem.lean](Lift/Theorem.lean) proves the final integer rate comparison. These parts use fixed parameters as detailed in Appendix B. The paper also gives a separate limiting proof.

## Verify

Use the pinned Lean 4.37.0 distribution, Bash and Python 3. No external Lean packages are required. Run in a clean copy.

```sh
LEAN_NUM_THREADS=4 bash verify.sh --fresh
```

The script builds the library and checks all 88 outputs of `#print axioms` in [Audit.lean](Audit.lean) against `propext`, `Classical.choice` and `Quot.sound`. The optional flag requests an extra replay. The underlying commands are

```sh
lake build Lift
lake env lean Audit.lean
lake env leanchecker --fresh Lift
```

For a separate local replay of the declarations used by all 88 audited results, keep the temporary export outside the distribution.

```sh
out=$(mktemp -d)
mapfile -t names < <(sed -n 's/^#print axioms //p' Audit.lean)
lake env leanexport Lift -- "${names[@]}" > "$out/proof.ndjson"
con-ron --verified --jobs=3 "$out/proof.ndjson"
con-leche --verified --jobs=2 "$out/proof.ndjson"
```

A clean build and fresh replay took about 92 seconds with four threads and under 720 MiB of resident memory. Independent replays with `con-ron --verified` and `con-leche --verified` accepted the same 13,219 declarations. These include the numerical constants used internally in the transfer.

## Sources and license

This development adapts parts of the [SortForge library](THIRD_PARTY.md) by Anton Totomanov. Reused code retains its MIT notice. The repository license is Apache-2.0.

