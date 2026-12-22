# Fully dynamic longest increasing subsequences with near-square-root update time

## Lean proof

The main theorem is [`DynamicLIS.Square.RAM.exact_dynamic_lis`](DynamicLIS/RamMain.lean#L110). It proves [Theorem 1.1](../paper/main.pdf#page=1) for the comparison RAM of Section 8. The [toolchain](lean-toolchain) is Lean 4.37.0. Only Lean and its standard library are needed for the proof.

## Verify

Run these commands from `lean/` with the pinned toolchain on the path, Bash and Python 3.10 or later. The scripts use two Lean threads by default.

```sh
lean --version
bash verify.sh --fresh
lake env lean -DwarningAsError=true \
  DynamicLIS/RamMain.lean
lake env lean -DwarningAsError=true Solution.lean
lake env lean -DwarningAsError=true Audit.lean
```

[`verify.sh`](verify.sh) runs `lake build` and [the source and axiom audit](audit.py). It rejects build warnings and checks the output of [`Audit.lean`](Audit.lean), including printed definitions, theorem types and 45 axiom reports. It also enumerates the proof modules’ 1,502 named declarations, including 850 theorems and lemmas, and checks `#print axioms` for each. Reports go to `.lake/reports/`. The final line of `Audit.txt` should give only `propext`, `Classical.choice` and `Quot.sound` for the main theorem.

The `--fresh` option additionally runs `lake env leanchecker --fresh Solution` to replay the proof, including `DynamicLIS.RamMain`, with the kernel. For a clean source build, start in a fresh checkout. The trusted base is Lean's kernel, the imported library environment and the three standard axioms above. The Python checks and native tests supply no proof terms.

To check the distributed files from this directory on a system with GNU coreutils, run

```sh
(cd .. && sha256sum -c SHA256SUMS)
```

To rebuild the [paper](../paper/main.tex), use `bash ../paper/build.sh` with pdfLaTeX, Latin Modern, AMS, mathtools, booktabs, microtype and hyperref. Check the supplied PDF checksum before rebuilding if the TeX installation differs.

## Independent statement

[Challenge.lean](Challenge.lean) imports only `Std`. Begin with `Guarantee` and `uniform_dynamic_lis` at the end. The only deliberate hole is in that isolated statement. [Solution.lean](Solution.lean) proves `DynamicLIS.Square.RAM.uniform_dynamic_lis` without importing the Challenge. [The configuration](comparator.json) selects this one declaration. [The metadata](formalization.yaml) records its scope and sources.

The proof side groups the same machine definitions in [Model.lean](DynamicLIS/Model.lean). Keeping them together gives the same auxiliary matchers. The source audit checks that the two copies and the theorem signatures agree. Comparator compares the elaborated statements and checks the proof closure.

`compiled_dynamic_lis` retains the identity of the compiled ROM. It implies the published `exact_dynamic_lis` with its original type. The following steps give the independent formulation.

- `Reached.resident` derives the internal invariant from a cold start and legal first replies. No caller has to establish a representation invariant.
- `peak_link` relates the explicit charge for the actual ROM to the original space bound. `Stage.guards` and `Audited.numeric` transfer the read, write, allocation and numeric checks to each concrete state.
- `Costed.numeric` preserves the first response and every prefix through it. `Against.play` follows the same time and storage dependent policy. `FullyDynamic.guarantee` combines these facts for the compiled program.

On Linux with bubblewrap and unprivileged user namespaces, start in a **separate clean copy** of `lean/` with no `.lake` directory and run

```sh
lake comparator --paranoid --json
```

The expected judgment is `accepted`. Locally, user namespaces were unavailable. The comparison was rerun on the audited, dependency-free project with `--inadvisably-no-sandbox`. This disables process isolation and is unsuitable for untrusted code. A local run does not establish a hosted preflight result. The Challenge exceeds the 300-line advisory threshold because the machine and cost semantics are explicit.

To inspect the statement and replay the solution independently after `verify.sh`, use

```sh
lake build Challenge
out=$(mktemp -d)
lake env leanexport Solution -- DynamicLIS.Square.RAM.uniform_dynamic_lis > "$out/solution.ndjson"
leanchecker --from-export "$out/solution.ndjson"
con-ron --jobs=2 --verified "$out/solution.ndjson"
```

Only the Challenge build should issue a statement-hole warning. The proof build excludes the Challenge.

## Read the statement

One valid [instruction layout](DynamicLIS/Model.lean) and one natural number $C$ precede the quantifier over capacities $n$. For each $n$, [`Scale`](DynamicLIS/Model.lean) chooses the first positive $b$ with $b^2\ge n$. This same $b$ works for all key types in `Type` with a linear order and decidable strict and weak comparisons.

[`FullyDynamic`](DynamicLIS/RamMain.lean) packages the following guarantees.

- [`Exact`](DynamicLIS/Model.lean) gives an attained length and an upper bound for every strictly increasing sublist. The legal zero-based edits cover all gaps and occupied ranks, including substitution.
- `preprocess` starts from the capacity and the initial word. `edit` preserves the resident invariant and returns the exact new length. `read` identifies the allocated pair whose first field is the length.
- Put $L=1+\lfloor\log_2(n+1)\rfloor$. [The budgets](DynamicLIS/Model.lean) are $CL^2(n+1)$ for initialization and peak words, and $CL^2b$ for an edit. We have $b^2\le 4(n+1)$. The theorem also bounds numerical word widths.
- `histories` covers every finite horizon. A policy may inspect the time and returned storage of initialization and each request, then stop or choose any legal next edit. A client cannot modify the storage directly. Client computation and memory are outside the RAM bound.

[`Costed`](DynamicLIS/RamResponse.lean) requires a first reply to exist. Every first reply must meet the budget and postcondition. Every intervening state through that reply must meet the memory, content, control and access conditions. Time counts [machine transitions](DynamicLIS/Model.lean). [Space](DynamicLIS/Model.lean) includes program storage, registers, stack, unread input and both banks, including unused cells. Keys are atomic. The theorem gives no bound on the wall time or memory use of a Lean executable.

## Proof guide

| Part | Selected files |
| --- | --- |
| Frontiers and strict LIS | [Optimal](DynamicLIS/Optimal.lean), [Inclusion](DynamicLIS/Inclusion.lean), [Monge](DynamicLIS/Monge.lean) |
| Local profiles and repair | [Splice](DynamicLIS/Splice.lean), [FastTree](DynamicLIS/FastTree.lean), [Repath](DynamicLIS/Repath.lean) |
| Ordered dictionaries | [MeasuredJoin](DynamicLIS/MeasuredJoin.lean), [MeasuredSplit](DynamicLIS/MeasuredSplit.lean) |
| Block code and propagation | [SquareMake](DynamicLIS/SquareMake.lean), [SquareForwardCell](DynamicLIS/SquareForwardCell.lean) |
| Two generations | [SquareRound](DynamicLIS/SquareRound.lean), [SquareReal](DynamicLIS/SquareReal.lean) |
| Instruction bounds | [SquarePolynomial](DynamicLIS/SquarePolynomial.lean), [SquareBudget](DynamicLIS/SquareBudget.lean) |
| Cold start and allocation | [RamTrail](DynamicLIS/RamTrail.lean), [RamAccess](DynamicLIS/RamAccess.lean), [RamRetired](DynamicLIS/RamRetired.lean) |
| Numeric program | [RamNumeric](DynamicLIS/RamNumeric.lean), [RamLower](DynamicLIS/RamLower.lean), [RamMain](DynamicLIS/RamMain.lean) |

## Independent replay

From `lean/` on Linux with the pinned native compiler and linker, run

```sh
lake build RamDriver
.lake/build/bin/RamDriver --size </dev/null
(cd .. && python3 -B \
  verification/test_ram.py \
  --maxlen 4 --maxcap 26 \
  --rounds 55 --replay --compare)
```

[The driver](RamDriver.lean) executes numeric addresses in a program of 1,352,792 instructions. [The test](../verification/test_ram.py) checks the decoded blocks, the copying schedule, allocation counts and timings. [The quadratic oracle](../verification/oracle.py) recomputes the answer after each edit by considering all earlier positions with strictly smaller keys. The cases include all ternary words through length four, repeated keys, large integers, empty states, edits near block boundaries and adaptive histories.

The run checked 320 histories, 10,996 edits, 11,316 reported states and 3,827 promotions. The numeric run took 963,935,737 controller transitions across these histories. Peak observations were 1,560,898 ticks for one edit and 390,726 pairs in one bank. A second run with a fixed allocation per history and a run using tree code agreed on the answers, timings and active allocations.

Even for $n=0$ the formal program provisions 80 billion pairs **per bank**. The tests start at the search for $b$, using smaller arrays that may grow, then replay with the observed peak allocation. [`startup_trail`](DynamicLIS/RamTrail.lean) covers the omitted sizing and initialization. [`Run.mirror`](DynamicLIS/RamCompact.lean) relates executions with the same active view. [`fastLink_eq`](DynamicLIS/RamLinker.lean) and [`Run.fast_timed`](DynamicLIS/RamObserve.lean) connect the executable representation to the program. The test harness, compiler and printed statistics are outside the proof.
