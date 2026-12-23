# Verifying the two-machine theorem

[Statement](Challenge.lean) · [Solution](Solution.lean) · [Axiom audit](Audit.lean) · [Comparator](comparator.json) · [Metadata](formalization.yaml) · [Paper](../paper/main.pdf)

## What is checked

The independent statement uses only the Lean prelude. It defines the problem, a first-order machine, four entry points and an online resource contract. The three declarations in [Solution.lean](Solution.lean) have the following meanings.

* **`Two.two_machines`** proves that depth at most two everywhere is equivalent to partition into two chronological lists. Each earlier job on the same machine finishes no later than the next start. The theorem allows repeated occurrences.
* **`Two.execution_unique`** proves that two terminating executions of the same code on the same input give identical outputs and work charges.
* **`Two.dynamic_two_machines`** gives a fixed algorithm, an absolute coefficient and a listing constant before quantifying over alphabets, initial lists, edits or size bounds. On every legal history it proves the count, the availability of an optimal listing and the bounds below.

The handle and both endpoints are ordered symbols. Separate key domains can use the tagged ordered sum. A job has positive length and covers its left endpoint only among its endpoints. The initial list can be empty or in any order. An insertion carries a free handle and a job, a deletion just a live handle. A deleted handle can be reused. Identical intervals with different handles coexist.

For a list of jobs, `Maximum` requires an attaining sublist and an upper bound on **every** feasible sublist. The reference update works on that list. The machine has access only to its input. In particular, an edit gets the current machine state and one request. On renewal, the program must itself export a permutation of the next active list. The next initializer is charged in full. The optional listing program must emit actual jobs, up to permutation of a feasible sublist, with exactly the optimal cardinality.

### Resource contract

Let $m$ be the initial size, $q$ the number of edits and $n$ the maximum number active, including the initial state. `TracesFit` also permits any upper bound $n$ on those sizes. Put $L=2+\lfloor\log_2(n+1)\rfloor$ and choose an integer pricing width $1\le w\le L$. Let $k$ be the uniform charge coefficient. For $s$ jobs currently active and optimum $a$, write $\Lambda(s,a)=1+a(1+\lfloor\log_2\max\{1,s/(a+1)\}\rfloor)$. This is [`Two.listingSize`](Two/Listing/Size.lean) since natural division rounds down and Lean sets the binary logarithm of zero to zero. Let $C$ be the absolute listing constant. The programs receive none of these parameters.

| Quantity | Upper bound |
| --- | --- |
| Startup including a count | $k(m+1)L^6/w$ |
| Startup and all updates with a count after each | $k((m+1)L^6+qL^9)/w$ |
| Peak arena charge including renewal | $k(n+1)L^9/w$ |
| Count instruction and delivery | $1+16L$ |
| Optional list and delivery for an optimum of size $a$ | $C\Lambda(s,a)$ worst case |
| Combined peak with temporary listing storage | $k(n+1)L^9/w+C(2n+1)$ |

An input list of length $u$, including a renewal, is charged $16L(u+1)$. An output list of length $a$ costs $32(a+1)$ to deliver. Each entry contains three symbols, and copying it takes a constant number of fields. Counts are separate. The machine counts immutable records by reference, unit comparisons on opaque symbols, arithmetic at $\max(b,\lfloor b^2/w\rfloor)$ for total operand length $b$ and binary-trie operations by explicit path costs. It charges all work in an arena against its space until retirement. The old arena, export and new initialization coexist in the peak bound. Listing can use its own scratch arena. Space excludes the caller's storage of delivered answers. All guarantees are deterministic. At width one the amortized edit charge is $O(L^9)$, and at width $L$ it is $O(L^8)$. Only the arithmetic price depends on width. A single edit can require rebuilding.

[`Two.scheduler`](Two/Cache.lean) is the closed program. [`Two.Ordered.implemented` and `Two.Ordered.Driver.verified`](Two/Driver.lean) fix it as the witness. The latter theorem also replays a driver that calls both reporting programs at every state. For active sizes $s_i$ and optima $a_i$, the separately counted listing work is at most $C\sum_{i=0}^q \Lambda(s_i,a_i)$. A balanced 2–3 tree is stored with each ticket subtree. Its construction is charged through a join along one path. Listing reads a stack of pointers and skips any subtree with no eligible start. The work per visit is constant. Each listing satisfies $\Lambda(s,a)\le 2s+1$.

The diagnostic recursion guard, counters and transcript belong to the interpreter. They are absent from the machine programs.

## Reproduction

Use the [pinned release](lean-toolchain) of Lean and Lake. There are no external Lake dependencies. From this directory, on a host supporting Comparator's sandbox, run

```sh
export LEAN_NUM_THREADS=2
python3 -B ../verification/replay.py
```

The script checks every project Lean source, copies the project without `.lake` to a fresh directory and runs the following commands there. Allow several minutes. The comparison runs multiple replay engines. CPU affinity can also be limited when sharing a machine.

```sh
lake build
lake build Challenge
lake env lean -j2 Audit.lean
lake env leanchecker --fresh Solution
lake comparator --paranoid --json
```

To build every named library and the optional exporter together, also run `lake build Two Solution Challenge emit`. The library `Two` consists of the modules below the `Two/` directory.

The Challenge has three intentional `by sorry` placeholders for comparison. They account for the three warnings when it builds. Solution imports neither Challenge nor the optional exporter. The script checks all sixteen printed axiom sets against `propext`, `Classical.choice` and `Quot.sound` and requires success from statement comparison, the axiom check and all six replay engines. The source scan is an additional hygiene check. It does not replace kernel replay.

The width bound covers a single fixed program. [The scaled semantics](Two/Machine.lean) and [the degree calculation](Two/Cost.lean) charge two powers for arithmetic. [GroveCost](Two/Frontier/GroveCost.lean) bounds the remaining integer work budget by a constant times $Hm+H^3t$ for $t$ assignments in one arena. [CampusBill](Two/Frontier/CampusBill.lean) includes the extra label changes per outer edit and the degree-three implementation factor. [Simulation](Two/Simulation.lean) transfers the charge to the priced finite machine.

Use `--scan-only` for just the source checks and `--kernel-only` to stop after fresh Lean replay. On a trusted, reviewed copy where UID mapping for the sandbox is unavailable, `--no-sandbox` passes `--inadvisably-no-sandbox` to Comparator. This removes isolation. Local testing used that fallback and obtained acceptance by Lean default, Lean paranoid, Lean4Lean, Nanoda, con-ron and con-leche. This is local evidence only. No hosted verification, editorial acceptance or registration is claimed.

### Local policy checks

[The policy script](../verification/policy.py) runs the available source, metadata, licence, version, Challenge import and core-notation checks. Use a clean trusted checkout of [PalomarSubmission at the pinned revision](https://github.com/PalomarRegistry/PalomarSubmission/tree/da3848c7ad9afbcc0b500209447885d2578bd38a) with its Python requirements and locked Ruby bundle available. Set `PIPELINE` to that checkout and `LICENSE_ROOT` to the repository directory containing `LICENSE`.

```sh
python3 -B ../verification/policy.py "$PIPELINE" --license-root "$LICENSE_ROOT"
```

This checks the complete project tree. Palomar intake checks every committed Lean file in the repository, even outside the selected Lake project. For an isolated release with this project's contents and the root license, the project path is `lean` and the configuration and metadata paths are `lean/comparator.json` and `lean/formalization.yaml`. The ordinary hosted full preflight is separate. The [test guide](../verification/README.md) covers independent Python checks and optional execution of the emitted instruction table.

## Proof map

| Part | Entry points below `Two/` |
| --- | --- |
| Greedy dominance and schedule equivalence | [Greedy](Two/Greedy.lean), [Timeline](Two/Timeline.lean) |
| Integer lifts and two-coordinate action | [Lift](Two/Lift.lean), [Action](Two/Action.lean) |
| Static summary and concatenation | [Block](Two/Block.lean) |
| Samples and descent | [Repair](Two/Repair.lean), [Mirrors](Two/Frontier/Mirrors.lean), [Probe](Two/Frontier/Probe.lean), [Route](Two/Frontier/Route.lean) |
| Temporal witnesses | [OneErase](Two/Frontier/OneErase.lean), [Witness](Two/Frontier/Witness.lean), [Thin](Two/Frontier/Thin.lean) |
| Two maps and correction | [Coupled](Two/Frontier/Coupled.lean), [ActiveChange](Two/Frontier/ActiveChange.lean) |
| Crossings and additive release bound | [BothCross](Two/Frontier/BothCross.lean), [CreditSum](Two/Frontier/CreditSum.lean), [StrictRelease](Two/Frontier/StrictRelease.lean) |
| Time batches and total cost | [Ledger](Two/Frontier/Ledger.lean), [GroveCost](Two/Frontier/GroveCost.lean) |
| Label changes and rebuilding | [Transfer](Two/Frontier/Transfer.lean), [CampusTrace](Two/Frontier/CampusTrace.lean) |
| Combining packed ticket sequences | [Rope](Two/Listing/Rope.lean), [Join](Two/Listing/Join.lean), [Books](Two/Frontier/Books.lean) |
| Listing and visit bound | [Select](Two/Listing/Select.lean), [Prune](Two/Listing/Prune.lean), [Visits](Two/Listing/Visits.lean), [Traversal](Two/Listing/Traversal.lean) |
| Compilation and work bounds | [Cost](Two/Cost.lean), [Recurse](Two/Recurse.lean), [CampusCode](Two/Frontier/CampusCode.lean) |
| Finite memory and execution | [Storage](Two/Storage.lean), [Execution](Two/Execution.lean), [Simulation](Two/Simulation.lean), [Implementation](Two/Implementation.lean) |
| Ordered alphabets and interpreter | [RankDepth](Two/RankDepth.lean), [ReplayRanks](Two/ReplayRanks.lean), [RankTrace](Two/RankTrace.lean), [Driver](Two/Driver.lean) |

[Block](Two/Block.lean) also gives a separate direct representation of the action of a block of $m$ integer jobs. It proves a length of $4m+1$ records, a join law using only the records, agreement with greedy from compatible lifted input pairs including the objective offset, and optimality from zero. These functional lemmas use simple list scans. The dynamic program uses sparse repairs and does not materialize the static tables.

An intermediate semantic value can specify an entire integer dictionary as a function. The representation proof executes the same code on finite tries. Only empty creation, path copies and charged lookups are available. An intermediate proof uses natural indices for symbols. The final proof transports executions and their exact charges to every ordered alphabet using a rank embedding on the support of the history. The embedding occurs only in the proof.

## Sources and production

The [one-machine construction](https://hexagonmath.org/2612.05435v1) supplied the idea of cumulative versions with sampled queries and a common old finish. We develop a coupled action, controlled historical responses and an additive bound for switching between branches of a maximum. The earlier [one-machine formalization](https://github.com/iwiwi/algorithm-proofs/tree/922c325a3dddd24d511c1235da05bc51e8296b7c/07-Exact-dynamic-interval-scheduling-with-polylogarithmic-update-time) is separate. [Gawrychowski and Pokorski](https://arxiv.org/abs/2203.14310v2) give the earlier exact multiple-machine result and the greedy rule. [Compton, Mitrović and Rubinfeld](https://arxiv.org/abs/2012.15002v5) allow approximation. The present theorem is exact, unweighted and restricted to two identical machines.

The user posed the problem, suggested directions and provided sources. OpenAI Codex using GPT-6 developed the construction, wrote the manuscript and formalization, built the tests and performed local checks. This is a self-assessment without a separate human review. Takuya Akiba is the author and responsible maintainer. The repository's Apache-2.0 license applies.
