# Exact dynamic interval scheduling with polylogarithmic update time

[Independent statement](Challenge.lean#L952) · [Proof](Solution.lean#L111) · [Original theorem](Interval/CensusTheorem.lean#L26) · [Model](Interval/Model.lean) · [Paper](../paper/main.pdf)

The comparison target is **`Scheduling.checked`**, the exact count and resource bounds of Theorem 1.1. The proof derives it from `Interval.Live.Engine.Census.scheduler`. The [Challenge](Challenge.lean) imports only Lean's bundled `Std`. It gives all definitions and has a single deliberate proof hole in the final theorem. The solution and its dependency closure are separate from the Challenge.

The [Comparator configuration](comparator.json) selects one theorem and no definition holes. The statement is 978 lines and 95,166 bytes. It exceeds the registry’s advisory size thresholds because it includes the entire controller.

## Contract

For any decidable strict total order, positive capacity $n$ and $m\le n$ initial intervals, the server issues handles in list order. Jobs are positive-length half-open intervals. Touching is allowed. Equal endpoints and duplicate intervals are allowed. Handle allocation uses the most recently freed slot, then a cursor if no free slot exists.

* [Legal requests](Challenge.lean#L769) insert below capacity or erase a live handle. Each new request may depend on all previous answers. The worker receives only the capacity parameters, its current state and one request.
* [Optimality](Challenge.lean#L25) means attainment by a pairwise compatible subcollection and an upper bound on every such subcollection. Positive length prevents selecting the same occurrence twice. [Checks](Challenge.lean#L809) uses the actual returned handle in the reference update. Every prefix, including initialization, has the exact answer and a two-step read with one active record.
* [Accounted](Challenge.lean#L919) relates every public reply to its executed steps. The [ledger](Challenge.lean#L716) requires termination, measured work, balances and peak space. The [two banks](Challenge.lean#L594) and [host history](Challenge.lean#L835) are indexed by the same step. The peak includes the input, free stack, scratch, reservations and overlapping storage during evacuation.

Let $T$ be the edit count, $L=2+\lfloor\log_2 n\rfloor$ and $C=32\cdot4096\cdot10^{18}$. Let $W$ be total work, $P$ peak words and $U$ final disposal. For $S$ steps, $A$ acquisitions and $R$ releases before shutdown, the checked equalities are $A=R+U$ and $W+U=S+2A$. The theorem gives

$$
\begin{aligned}
W+U &\le CL(m+1)+CL^3T+(2m+3)+4T,\\
P &\le 8Cn.
\end{aligned}
$$

The initialization bound is the first inequality at $T=0$, also stated separately. The remaining time bound is amortized. The constants are conservative and have no practical significance.

## Proof map

The [model](Interval/Model.lean) collects the definitions used in the comparison in declaration order. This keeps Lean's generated matchers consistent with the self-contained statement. Comparator checks the reachable definitions as well as the theorem type. No definition value is left to the solution.

1. [LiveQuery](Interval/LiveQuery.lean) combines explicit runs and a low-count index. [LiveRevise](Interval/LiveRevise.lean) proves deletion repair. [LiveGeometry](Interval/LiveGeometry.lean), [LiveEdit](Interval/LiveEdit.lean) and [LiveEpoch](Interval/LiveEpoch.lean) bound the charges over edits and rebuilds.
2. [PhysMeasure](Interval/PhysMeasure.lean) relates addressed traversals to structural charges. [Engine.fromTable](Interval/StepProgram.lean#L225) proves by definitional equality that the [controller](Challenge.lean#L427) implements the 73 request rules and 131 return rules used by the proofs. [DeviceProfile](Interval/DeviceProfile.lean) connects execution to measurement.
3. [Online.scheduler](Interval/OnlineTheorem.lean) adds the handle service. [Format.scheduler](Interval/FormatTheorem.lean) verifies the encodings and conservation equations. [Census.scheduler](Interval/CensusTheorem.lean) gives simultaneous storage histories.
4. [Scheduling.fromCall](Solution.lean#L73) combines those histories with per-call accounting and numerical bounds. [Scheduling.fromHistory](Solution.lean#L92) iterates this argument. [Scheduling.openingBound](Solution.lean#L100) extracts the cost of the initial reply. These lemmas prove [Scheduling.checked](Solution.lean#L111).

The comparison includes fixed address ranges, arithmetic limits, public field bounds and meter bounds at every step. The published theorem additionally supplies [lossless record codecs](Interval/FormatTheorem.lean), [internal operand checks](Interval/RegisterWord.lean) and [coverage of the encoded references](Interval/CensusCall.lean). These remain proved in the library. The shorter comparison statement expresses the live storage and overlap requirements directly on the controller states.

## Machine assumptions

A dispatch case uses boundedly many operations. A key or a stable reference takes one word. Comparisons, copying, indexed reads, appending at a cursor, following a pointer, fixed-record acquisition and release, and arithmetic on $117+4(L-1)$-bit words have unit cost. Lengths and subtree sizes are cached. Unused addresses may be reserved without filling them.

The formal charges are for this machine. Lists can denote indexed arrays. Native Lean execution time, compiler output, allocator behavior and client-retained copies are outside the theorem. The result concerns cardinality at fixed capacity on one machine.

## Reproduce

Use Bash, Python 3.10 or later, awk, grep and the [pinned Lean distribution](lean-toolchain). There are no external Lean packages. Run from this directory.

```sh
lake build
bash verify.sh
lake env leanchecker --fresh Solution
lake comparator --config comparator.json
```

The single expected warning is the isolated Challenge proof hole. The [audit](Audit.lean) prints the selected definitions and types. Temporary drivers print axiom closures, which [audit.py](audit.py) checks against the three standard axioms. The expected summary is

```text
Checked 3545 results. All dependencies are within ['Classical.choice', 'Quot.sound', 'propext']
69 selected statements and dependency reports matched
```

For a fresh Lake build in a temporary directory, followed by direct checks of every proof file with zero trust and warnings as errors, run `bash verify.sh --fresh`. The Challenge is checked separately with its expected warning.

Comparator uses bubblewrap by default. On the local test host, user namespace creation was denied. For a reviewed local copy the command used there was

```sh
lake comparator --config comparator.json --inadvisably-no-sandbox
```

This removes process isolation. Use the default sandbox for untrusted code. Both the ordinary local comparison and a second one using a separately compiled, renamed Challenge export passed. The solution export also passed NanoDa and con-ron in verified mode. The checker revision is [pinned here](https://github.com/PalomarRegistry/PalomarSubmission/blob/3b141ab0924673aa660985e7c1b3ac51442e5663/checker-revisions.json). These are local checks. The [metadata](formalization.yaml) describes scope and provenance.

## Independent tests

```sh
bash ../verify/replay.sh
bash ../verify/replay.sh --extended
```

The [source audit](../verify/check-instructions.py) checks recursion, external symbols and array operations. The [public replay](../verify/online.py) compares every prefix with [static interval DP and exhaustive enumeration](../verify/physical.py). The DP sorts by finish and binary-searches the compatible prefix. The exhaustive oracle enumerates subsets at population at most eight. Tests cover ties, duplicate intervals, reuse, empty states and epoch changes.

The [controller](../verify/device.py) and physical replays also use an injected counter to force evacuation outside legal public runs. [FormatCheck](../verify/FormatCheck.lean) walks the controller and compares storage and step counts with the accounting folds on four streams. Test output is never a premise of a proof.
