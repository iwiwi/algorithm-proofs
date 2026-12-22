# Verifying fully dynamic planar reachability

[Paper](../paper/main.pdf) · [Main theorem](Reach/Problem.lean) · [Independent statement](Challenge.lean) · [Proof against that statement](Solution.lean) · [Selected declarations](Audit.lean)

## Statement

```lean
Reach.Model.verified_planar :
  Reach.Model.ExactPlanarRAM
```

The theorem has no premises. There are two fixed finite instruction lists and natural constants $C>0$ and $d$. For each $n$ there are common space and time bounds $s,T$ for every legal initial graph and every finite legal history. Put $N=n+2$, $L=1+\lfloor\log_2 N\rfloor$, $w=CL$ and $K=CL^d$. The space bound satisfies $5+n\le s\le 2^w$ and $s\le KN$. The time bound satisfies $T^8\le K^8N^5$.

The initial list has $m$ distinct arcs on `Fin n`. Initialization, including $5+2m$ input words, costs at most $KN$. Each command is given by overwriting three cells. The bill includes four transfers and execution through halt. A query must return the correct bit in at most $T$ steps. The sum for the edits in every prefix with $u$ edits is at most $uT$. A reset is charged to the edits. Repeated queries cannot finance a reset. Peak space includes temporary data. The programs work on unsigned $w$-bit words with bounded addresses. [Target.lean](Reach/Target.lean) defines the instructions and their costs.

The simple undirected support must be planar each time. The sphere maps are existential witnesses in the promise. The machine sees only the input words and each successive command. The equivalent theorem [verified_sequences](Reach/RAMResult.lean) uses forbidden minors. Legal lists include all finite prefixes chosen using earlier answers. There is no probability of error or fixed horizon.

## Proof guide

1. [Planarity](Reach/PlanarEquivalent.lean) and the [construction of sphere maps](Reach/WagnerSphere.lean) relate the two promises. [Initialization](Reach/PollCold.lean) charges for the actual rotation search, tables and summaries.
2. [Change detection](Reach/PollChange.lean) locates affected ports. [Stability](Reach/RailStable.lean) justifies leaving other entries alone. [Repair](Reach/RailRepair.lean) uses [signed recompression](Reach/WeldRun.lean) and [promoted endpoints](Reach/PromoRun.lean). [Extraction](Reach/RailExpose.lean) finds the query regions.
3. [Answers](Reach/PollAnswer.lean) and the [phase budget](Reach/PollBudget.lean) feed the [online construction](Reach/PollDriver.lean). The [compiler](Reach/WordCompile.lean), [heap accounting](Reach/HeapBudget.lean) and [periodic execution](Reach/PeriodicRAM.lean) give instruction and allocation bounds. [Prefix accounting](Reach/RAMAccount.lean) separates update time from query time.
4. [Challenge.lean](Challenge.lean) imports only Std. It defines `ContractAudit.Statement` using arc lists, explicit walks, excluded minors and a fuel-bounded interpreter. [Solution.lean](Solution.lean) proves `ContractAudit.checked : ContractAudit.Statement`. The [comparison script](scripts/verify_contract.py) checks the instruction alphabets and the specification text, then compares 21 printed declarations and the target type in separate Lean invocations.

## Reproduce

Run from the paper directory, one level above this file. Use a fresh checkout on Linux, Bash, GNU coreutils, Lean and Lake from [the pinned toolchain](lean-toolchain) and Python with assertions enabled. The Lake manifest contains no external packages. The graph tests additionally use the Lean C toolchain and NetworkX. The tested versions were Lean 4.35.0-rc2, Python 3.12 and NetworkX 3.5.

```sh
sha256sum --quiet -c SHA256SUMS
bash lean/verify.sh --full
bash verification/test.sh --full
```

For a shorter check omit `--full` from the proof command and use `bash verification/test.sh --quick`. The scripts write under `lean/.lake` and `lean/results`. To inspect the headline types and axioms directly after building, run

```sh
cd lean
lake env lean Audit.lean
cat results/Contract.txt
```

The proof check builds the library and Solution, checks the isolated statement, checks 13 theorems in the Solution and checks both evaluator proofs. The only expected warning is for the single `sorry` in the independent question, `Challenge.lean`. The Solution imports only `Reach.Problem`. It neither imports the question nor contains any placeholders.

[Audit.lean](Audit.lean) reports 58 selected types and axiom lists. The full check also prints the types and axiom dependencies of 5,937 named library theorems. The only axioms reported for the main result are `propext`, `Classical.choice` and `Quot.sound`.

[Kernel replay](scripts/VerifyKernel.lean) starts from Init and Std at trust level zero and replays the project modules in order. The check compares the types and bodies of 18,590 safe constants. The main theorem reaches 8,814 project constants. The script checks 50 selected dependencies and writes the theorem names in the closure to `results/ram-dependencies.txt`. The counts of named source theorems and kernel declarations differ because elaboration generates declarations. Replay uses Lean's own kernel. The trust base includes the pinned Lean distribution and its standard library.

## Comparator

The [configuration](comparator.json) selects the single declaration `ContractAudit.checked : ContractAudit.Statement`. The [metadata](formalization.yaml) describe the claim, sources, proof and verification scope. From a fresh copy of this Lean directory, on Linux with bubblewrap and support for the Lake sandbox, run

```sh
LEAN_NUM_THREADS=2 lake comparator
```

The local comparison used two exports. The question was compiled under a fresh module name with only the standard library available. The Lean kernel, con-ron in verified mode and NanoDa accepted the solution export. The local host restricted user namespaces, so the export comparison ran without the Lake sandbox. This check does not establish registry acceptance.

## Executable checks

[TraceCheck.same_stream](scripts/TraceCheck.lean) relates the visible responses of the RAM programs to the reference Lean evaluator. [IndexedPoll.raw_eq](scripts/IndexedPoll.lean) proves that the evaluator used in the tests produces the same stream. This evaluator can materialize dense relations. Timing it does not measure the proved RAM bounds. The native compiler, input parser and Python test code are outside the proof.

- The [directed BFS tests](../verification/test_poll.py) check 2,639 answers in nine instances. They exercise loops, repeated writes, joins and splits of strong components, rollback and resets. In one instance the next arc is legal although its ends have no common face in the inherited drawing.
- The [threshold test](../verification/test_threshold.py) compares 97 answers with BFS and transitive closure at $n=255$. A component of size 26 forms at the 64th edit, when the phase resets.
- The full run also visits all 4,096 loopless digraphs on four labels in Gray order. Each batch starts with an explicit graph. All 65,536 answers are checked against directed BFS. A [separate Warshall enumeration](../verification/verify_gray.py) checks the batch sizes and eight totals.

Omit `--full` on the test command to run just the first two tests. The exhaustive check takes considerably longer than the smaller cases.
