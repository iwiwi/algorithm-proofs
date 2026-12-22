# Breaking the $n^{2/3}$ barrier for online dynamic planar distances

[Paper](../paper/main.pdf) · [Statement](Challenge.lean) · [Proof](Planar/HMain.lean) · [Solution](Solution.lean) · [Audit](Audit.lean) · [Replay](Dependencies.lean)

## Verify

From this directory in a fresh copy, with Lean 4.37.1, Bash, GNU coreutils, diff and Python 3.10 or later, run the following commands. The [manifest](lake-manifest.json) has no package dependencies. No network is needed once the [pinned toolchain](lean-toolchain) is installed.

```sh
lean --version
LEAN_NUM_THREADS=2 bash verify.sh --full
bash ../verification/test.sh
```

[The script](verify.sh) builds the library, checks the main file directly and runs the statement and axiom audit. It checks the two separate specification files, compares their printed declarations and scans the proof sources. The `--full` option adds all named theorem axiom checks and a kernel replay. For a shorter inspection after building, run the following commands.

```sh
lake env lean -DwarningAsError=true Planar/HMain.lean
lake env lean -DwarningAsError=true Audit.lean
lake env lean --run Dependencies.lean
```

## Comparator

The [configuration](comparator.json) selects `Planar.SCPU.Heap.online_distances`. Run the following command in a **separate clean copy** of this directory with no `.lake` build cache. The standard sandbox requires Linux with working bubblewrap and unprivileged user namespaces.

```sh
LEAN_NUM_THREADS=2 lake comparator --json
```

The [metadata](formalization.yaml) describe the statement, sources, scope and checks. The [proof](Solution.lean) imports `Planar.HMain` and applies `Planar.SCPU.Heap.exact_distances`. The [standalone statement](Challenge.lean) imports only `Std`. Its one intentional `sorry` ends the Challenge theorem and produces a warning when checking that file. The library and Solution import no part of Challenge.

## Statement

The main result is [`Planar.SCPU.Heap.exact_distances`](Planar/HMain.lean). Fix natural numbers $D,E$. There exist a finite device and natural constants $b,h,w$ before the choice of $n\ge 2$. Put $L=\lfloor\log_2 n\rfloor+2$ and $F=L^h$. The same budgets work for all admissible inputs of size $n$.

| Budget | Meaning | Inequality |
| :--- | :--- | :--- |
| $P$ | Startup including reservation, and peak words | $P\le n^b F$ |
| $B$ | One-time update credit in addition to startup | $B^{23}\le n^{24} F^{23}$ |
| $J$ | Any one assignment | $J^{23}\le n^{17} F^{23}$ |
| $A$ | Update rate after the credit | $A^{23}\le n^{15} F^{23}$ |
| $Q$ | Any one query | $Q^{23}\le n^{15} F^{23}$ |

The [word range](Planar/Model.lean) satisfies $10(P+Dn+n^E+n+1)<2^{wL}$. Integers can use several words. The [embedding](Planar/Model.lean) is a connected spherical map with $m\le Dn$ directed arcs, each a separate ribbon, and $k\le n$ auxiliary ribbons. Disconnected support needs supplied connecting ribbons. They contribute no arcs to the distance problem. Initial and assigned lengths belong to $0,\ldots,n^E$. Only genuine lengths can change. Loops, parallel arcs and repeated boundary vertices are allowed.

[`Exact`](Planar/Model.lean) requires a walk attaining a finite answer and a lower bound against every walk. Infinity means no walk exists. An empty walk costs zero. The device returns $d+1$ for distance $d$ and zero for infinity.

[`Service`](Planar/Model.lean) gives a state invariant with nonnegative credit. [`Guarantee`](Planar/Model.lean) quantifies over every legal request list from one initialized store. The invariant persists through queries with unchanged credit. The [replay of requests](Planar/Model.lean) totals at most $B+jA$ for $j$ assignments and $qQ$ for $q$ queries, separately. The counters and accumulated replies are observations of the execution. The machine receives only the next request and the retained store. The bound covers adaptive streams of arbitrary finite length. [`Heap.strict`](Planar/HTarget.lean) checks the exponent difference $2/3-15/23=1/69$ by integer arithmetic. The literature comparison is outside Lean.

## Reading the proof

- [Plan](Planar/SPlan.lean) constructs the hierarchy from the tape. The arguments include [completion](Planar/QAugment.lean), [cut search certificates](Planar/SCertificate.lean), [Monge order](Planar/QMonge.lean) and [search](Planar/SMatrix.lean).
- [Alarm](Planar/RAlert.lean), [recovery](Planar/SRecovery.lean) and [shifted minima](Planar/SBreaks.lean) control invalidation and reconstruction in the private metric. The [overlay](Planar/SOverlay.lean) accounts for arbitrary reversals.
- [Amortization](Planar/SAmend.lean) pays for both ordinary repairs and restarts. The [global state](Planar/SVersion.lean) supports [assignment](Planar/SReplacing.lean) and [query](Planar/SServing.lean). [Uniformity](Planar/SUniform.lean) fixes the programs.
- The [command semantics](Planar/Model.lean) charge both branches of a pair, the selected branch of a test and traversal frames. [Scalar arithmetic](Planar/Model.lean) is charged by bit length. [Realization](Planar/HRealize.lean) and [execution](Planar/HEval.lean) connect the commands to heap steps. [Calls](Planar/Model.lean) include input, output, allocation, reference counts and [collection](Planar/HCollect.lean). [Finite representations](Planar/HPacked.lean) and [service](Planar/HService.lean) establish space and time for this machine.

The result proves existence of programs on this abstract random-access heap. It supplies neither a compiled graph service nor bounds on Lean evaluation time. Preprocessing and space exponents are existential. The theorem gives no simultaneous worst-case improvement.

## Statement checks and trust

The [model](Planar/Model.lean) contains the definitions used by the proof. Challenge independently elaborates a copy of these interface definitions, so comparison checks for drift. The [print list](../verification/Print.inc) compares 136 printed declarations and the full theorem type. Comparator also follows the declarations in that type. No definition is treated as a user-specified comparison target. The correspondence between this specification and the paper still requires mathematical review.

[Audit.lean](Audit.lean) prints the model and checks types and axioms for 19 declarations including the Solution theorem. The [source scan](../verification/audit.py) checks the import closure and generates axiom requests for 3,516 named library theorems and lemmas. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The main theorem uses all three. The arithmetic comparison uses none.

[Dependencies.lean](Dependencies.lean) starts with a trust-level-zero environment containing `Init` and `Std`. It replays the project modules in import order with Lean's kernel, checks types and compares transitive references before and after replay. The checked library contains 391 modules including the root and 13,951 replayed constants. The main theorem reaches 9,087 project constants, including 6,076 theorem constants counting generated declarations. The 69 partial recursion helpers and 22 unsafe constructor index helpers generated by the compiler are outside the proof closure. The driver rejects any partial or unsafe proof dependency and any project axiom declaration.

The trusted base is the pinned Lean kernel, its standard environment and the stated axioms. Replay uses the same kernel. Source scans, comparisons and experiments supply no proof premises.

## Separate regression checks

[Run the tests](../verification/test.sh) with Python assertions enabled. Seeds 1205023 and 481975 exercise 22 small scenarios and 1,324 assignments including ties, zero lengths, broken paths and repeated reversals. The [independent oracle](../verification/tests/oracle.py) computes static distances. Of 1,085,102 ordered comparisons, 294,261 are unreachable and 225,873 are zero off the diagonal. The [repair experiment](../verification/tests/repair.py) uses small cutoffs, coordinates and explicit scans. The [search test](../verification/heap-check.lean) checks 484 Lean searches and 2,904 labels. The [interpreter tests](../verification/device.lean) include 17 signed chains, 1,089 scalar operations, two traversals and 81 calls. These checks exercise components separately. They do not extract the existential program or estimate its complexity.
