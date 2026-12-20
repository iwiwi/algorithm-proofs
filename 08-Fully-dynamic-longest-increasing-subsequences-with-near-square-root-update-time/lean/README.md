# Fully dynamic longest increasing subsequences with near-square-root update time

## Lean proof

The main theorem is [`DynamicLIS.Square.RAM.exact_dynamic_lis`](DynamicLIS/RamMain.lean#L98). It proves [Theorem 1.1](../paper/main.pdf#page=1) for the comparison RAM of Section 8. The [toolchain](lean-toolchain) is Lean 4.35.0-rc2. Only Lean and its standard library are needed for the proof.

## Verify

Run these commands from `lean/` with the pinned toolchain on the path, Bash and Python 3.10 or later. The scripts use two Lean threads by default.

```sh
lean --version
bash verify.sh --fresh
lake env lean -DwarningAsError=true \
  DynamicLIS/RamMain.lean
lake env lean -DwarningAsError=true Audit.lean
```

[`verify.sh`](verify.sh) runs `lake build` and [the source and axiom audit](audit.py). It rejects build warnings and checks the output of [`Audit.lean`](Audit.lean), including printed definitions, theorem types and 35 axiom reports. It also enumerates the library's 1,475 named declarations, including 836 theorems and lemmas, and checks `#print axioms` for each. Reports go to `.lake/reports/`. The final line of `Audit.txt` should give only `propext`, `Classical.choice` and `Quot.sound` for the main theorem.

The `--fresh` option additionally runs `lake env leanchecker --fresh DynamicLIS.RamMain` to replay the proof with the kernel. For a clean source build, start in a fresh checkout. The trusted base is Lean's kernel, the imported library environment and the three standard axioms above. The Python checks and native tests supply no proof terms.

To check the distributed files from this directory on a system with GNU coreutils, run

```sh
(cd .. && sha256sum -c SHA256SUMS)
```

To rebuild the [paper](../paper/main.tex), use `bash ../paper/build.sh` with pdfLaTeX, Latin Modern, AMS, mathtools, booktabs, microtype and hyperref. Check the supplied PDF checksum before rebuilding if the TeX installation differs.

## Read the statement

One valid [instruction layout](DynamicLIS/RamLayout.lean) and one natural number $C$ precede the quantifier over capacities $n$. For each $n$, [`Scale`](DynamicLIS/SquareScale.lean) chooses the first positive $b$ with $b^2\ge n$. This same $b$ works for all key types in `Type` with a linear order and decidable strict and weak comparisons.

[`FullyDynamic`](DynamicLIS/RamMain.lean) packages the following guarantees.

- [`Exact`](DynamicLIS/Spec.lean) gives an attained length and an upper bound for every strictly increasing sublist. The legal zero-based edits cover all gaps and occupied ranks, including substitution.
- `preprocess` starts from the capacity and the initial word. `edit` preserves the resident invariant and returns the exact new length. `read` identifies the allocated pair whose first field is the length.
- Put $L=1+\lfloor\log_2(n+1)\rfloor$. [The budgets](DynamicLIS/RamRates.lean) are $CL^2(n+1)$ for initialization and peak words, and $CL^2b$ for an edit. We have $b^2\le 4(n+1)$. The theorem also bounds numerical word widths.
- `histories` covers every finite horizon. A policy may inspect the time and returned storage of initialization and each request, then stop or choose any legal next edit. A client cannot modify the storage directly. Client computation and memory are outside the RAM bound.

[`Costed`](DynamicLIS/RamResponse.lean) requires a first reply to exist. Every first reply must meet the budget and postcondition. Every intervening state through that reply must meet the memory, content, control and access conditions. Time counts [machine transitions](DynamicLIS/RamEngine.lean). [Space](DynamicLIS/RamLedger.lean) includes program storage, registers, stack, unread input and both banks, including unused cells. Keys are atomic. The theorem gives no bound on the wall time or memory use of a Lean executable.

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
