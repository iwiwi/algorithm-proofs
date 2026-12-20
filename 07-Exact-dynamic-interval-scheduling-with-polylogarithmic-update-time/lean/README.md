# Exact dynamic interval scheduling with polylogarithmic update time

[Statement](Challenge.lean) · [Solution](Solution.lean) · [Main theorem](Interval/CensusTheorem.lean) · [Audit](Audit.lean) · [Paper](../paper/main.pdf)

The library proves Theorem 1.1 for the comparison machine in Section 7. The main declaration is `Interval.Live.Engine.Census.scheduler`. It applies to one deterministic worker, including its handle allocator, the computation of the answer and reclamation. The worker takes no future requests, cost estimates or witnesses of optimality.

## What is proved

* A [domain](Interval/Endpoint.lean) has a decidable strict total order. A [span](Interval/OnlineInput.lean) carries its positive-length proof. The initial list of length $m\le n$ receives handles $0,\ldots,m-1$ in order, for any fixed positive capacity $n$.
* [Admissibility](Interval/OnlineRequests.lean) requires spare capacity for insertion and a live handle for deletion. The [pool](Interval/OnlinePool.lean) reuses the most recently released handle first, then advances a cursor. The logical input is any finite list of legal requests. Each prefix can be chosen adaptively, as `Online.edit` takes only the fixed parameters, current server and current request.
* [Online.Checks](Interval/OnlineWorker.lean) checks initialization and every reply. It uses the returned handle in the reference update. Each [maximum packing](Interval/Packing.lean) is attained by a pairwise compatible subcollection and bounds every such subcollection. Either finish may equal the other start. Repeating the very same occurrence is incompatible with positive length. Different handles may have equal endpoints. An extra read returns the answer in two steps with one active record.
* [Format.Trace](Interval/FormatHistory.lean) relates these replies to instruction traces, including the final call. [Census.History](Interval/CensusCall.lean) uses simultaneous bank and host histories for the fields of a call. The theorem also gives lossless representations, fixed address ranges and arithmetic bounds.

Write $T$ for the number of edits, $L=2+\lfloor\log_2 n\rfloor$ and $C=32\cdot4096\cdot10^{18}$. Sum the reported work to get $W$ and take the maximum peak to get $P$. Let $U$ be the remaining records at shutdown. With $S$ steps, $A$ acquisitions and $R$ releases before shutdown, the theorem gives $A=R+U$ and $W+U=S+2A$. In particular,

$$
\begin{aligned}
W+U &\le CL(m+1)+CL^3T\\
&\quad +2m+3+4T,
\end{aligned}
$$

$$
P\le 8Cn.
$$

Taking $T=0$ bounds initialization. The linear bound covers the eight reserved address ranges. These constants are upper bounds in the formal units. They give no useful practical prediction.

## Reading the proof

1. [LiveQuery](Interval/LiveQuery.lean) combines the stored runs and the low-count index. [LiveRevise](Interval/LiveRevise.lean) proves deletion repair, including the change in cuts. [LiveGeometry](Interval/LiveGeometry.lean) bounds the mass of the affected versions. [LiveEdit](Interval/LiveEdit.lean) and [LiveEpoch](Interval/LiveEpoch.lean) carry the credit through edits, collection and epoch changes.
2. [PhysMeasure](Interval/PhysMeasure.lean) relates addressed traversals to the structural charges. [StepProgram](Interval/StepProgram.lean) defines the dispatcher. [DeviceLoop](Interval/DeviceLoop.lean) and [DeviceProfile](Interval/DeviceProfile.lean) connect execution to its measurements. [Device.theorem4](Interval/DeviceVerified.lean) proves the stream bound for explicit slots.
3. [Online.scheduler](Interval/OnlineTheorem.lean) adds the public interface. [Format.scheduler](Interval/FormatTheorem.lean) includes the record encodings and the conservation equations. [Census.scheduler](Interval/CensusTheorem.lean) adds the storage histories. The [separate statement](Challenge.lean) uses the same definitions and spells out the constant. It imports the supporting library through `Interval.CensusCall`. It does not import the final theorem. [Scheduling.checked](Solution.lean) checks the theorem directly at this type by definitional equality. This is a local type comparison in shared vocabulary.

## Cost model and scope

A step dispatches one of a fixed number of cases or performs a public interface action. A case uses boundedly many primitive operations. Key comparison and copying, indexed access, appending at a cursor, following a pointer, fixed-record acquisition and release, and arithmetic on $O(L)$-bit words have unit cost. Lengths and subtree sizes are cached. The numerical width is $117+4(L-1)$ bits. A key or stable reference fits in one key word. Unused addresses may be reserved without filling them. The space charge includes temporaries, retained paths, the free stack and simultaneous copies during evacuation.

The theorem concerns these operational units. The interpretation of a primitive as constant time is part of the machine model. Some arrays are denoted by Lean lists. No claim is made about native list indexing, compiler output, operating-system allocation, or the memory occupied by diagnostic traces. The theorem gives no worst-case polylogarithmic edit guarantee, capacity changes, schedule enumeration, weights or multiple machines.

## Verify locally

Use Bash, Python 3.10 or later, awk, grep and the [pinned Lean distribution](lean-toolchain). There are no external Lean dependencies. Run here with the toolchain installed.

```sh
bash verify.sh --fresh
```

The [script](verify.sh) builds a temporary source copy with Lake, then checks each library file and both statement files directly with zero trust, warnings as errors and two threads. The pinned toolchain uses `-Dexperimental.module=true` for module headers. The [audit](Audit.lean) prints definitions and selected types. Lean 4.24 requires a non-module driver for `#print axioms`, so the script generates two temporary drivers. The [checker](audit.py) compares the 65 selected reports with the full list. Expect the final lines

```text
Checked 3541 results. All dependencies are within ['Classical.choice', 'Quot.sound', 'propext']
65 selected statements and dependency reports matched
```

For an incremental build and the same type and axiom checks, omit `--fresh`. For a short inspection of the types, run

```sh
lake build
lake env lean -Dexperimental.module=true --trust=0 -j2 -M4096 -DwarningAsError=true Audit.lean
```

The logical result relies on the pinned Lean kernel, its bundled library and the three standard axioms listed above. No test data or Python result enters a proof. The auxiliary scripts, textual scans and the correspondence between the machine primitives and word operations are open to separate review.

## Independent tests

Run here after the proof check.

```sh
bash ../verify/replay.sh
```

The [source check](../verify/check-instructions.py) inspects the dispatcher and supporting definitions for recursion, array operations and external symbols. The [public replay](../verify/online.py) compares every prefix against [static interval DP and exhaustive enumeration](../verify/physical.py). The DP sorts by finish and binary-searches the compatible prefix. Exhaustive checks enumerate subsets at population at most eight. The default public suite has 57 streams, 1,733 edits, 1,790 DP comparisons and 1,324 exhaustive comparisons. It exercises repeated endpoints, handle reuse, empty states and epoch changes.

The [controller replay](../verify/device.py) and physical replay include separate tests with an injected counter to force evacuation. Those states are outside the legal public run. [FormatCheck](../verify/FormatCheck.lean) independently walks the dispatcher on four streams and compares the storage and step counts with the accounting folds. These checks are regression tests only.
