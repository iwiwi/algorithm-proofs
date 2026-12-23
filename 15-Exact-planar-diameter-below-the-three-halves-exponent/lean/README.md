# Verification guide

[Paper](../paper/main.pdf) · [Independent statement](Challenge.lean) · [Solution](Solution.lean) · [Audit](Audit.lean) · [Comparator](comparator.json) · [Metadata](formalization.yaml)

## Five fixed programs

Each declaration in namespace `Diameter` chooses a program and a constant before quantifying over input sizes. The [machine](Diameter/Machine/Model.lean) evaluates finite syntax with linked environments, exact integers and persistent sequences. The input contains materialized arrays and no code. The [walk specification](Challenge.lean) defines shortest distances, the maximum over all ordered pairs and the vector of outgoing eccentricities. The returned pair is `(-1, [])` for infinity. A finite answer contains a nonnegative diameter and all eccentricities in vertex order. The single vertex returns `(0, [0])`.

| Theorem | Promise | Additional data |
| --- | --- | --- |
| `exact_planar_diameter` | `Legal` | Every cost is in $[0,W]$. |
| `signed_planar_diameter` | `Directed` | No extra data. The finite metric has a common triangle-slack divisor and bounded total endpoint round trips in those units. |
| `banded_planar_diameter` | `Banded` | A logarithmic list of triples narrows the spacing of bands of shortest distances. The final metric has the preceding promise. |
| `phased_planar_diameter` | `Phased` | An anchor, spacing and radius specify bands of anchored slacks. Two resulting dart tables satisfy independent mean bounds. |
| `hub_planar_diameter` | `Starred` | A core column with the signed promise and a length-restricted list of vertices cover all improved darts. A strongly connected input requires a strongly connected core. |

All five inputs give a nonempty connected simple support, spherical rotation, faces and integral dart costs. See the structures above the machine in [Challenge](Challenge.lean) for every quantifier, including the two orientations in the sums. The last four allow absence coded by $n^3+1$, require absolute present costs at most $n^2$ and exclude negative closed walks. The finite metric conditions require no distance table or unit as input.

The predicate `Within` gives, for one worst-case execution including preprocessing,

$$
t^{6784}\le C n^{10175},\qquad
W^{1024}\le n\implies t^{3328}\le C n^{4991},\qquad
W^{6336}\le n\implies t^{2176}\le C n^{3263}.
$$

Each promise includes $W^{512}\le n$. Unit costs work with $W=1$. The integer inequalities give the three advertised exponents. The word simulation, peak storage and comparison with previous work are separate paper arguments.

## Proof map

* [Input sparsity](Diameter/SimpleInput.lean), [rotation library](Diameter/Rotation/), [division](Diameter/Levels.lean), [disk plan](Diameter/DiskPlan.lean) and [cofacial distances](Diameter/MSSP.lean) build the geometry. Closure replaces every excursion. For an outside target the last visit to the source region supplies a port. A [leaf](Diameter/LeafMetric.lean) retains both the local option and the options via ports.
* [Profiles](Diameter/Profiles.lean), [terminal search](Diameter/TerminalSolver.lean), [comparison](Diameter/Short/OneSided.lean) and [global names](Diameter/Short/Judge.lean) supply the weights. [Fans](Diameter/FanDiagram.lean), [three-site decisions](Diameter/Triangle.lean), [sweep](Diameter/Sweep.lean), [windows](Diameter/Window.lean) and [slots](Diameter/OptionSlots.lean) handle many sources together.
* [Parameters](Diameter/Tuning.lean), [terminal costs](Diameter/TerminalPower.lean), [scale induction](Diameter/ScaleList.lean), [coverage](Diameter/Covered.lean) and [uniform inequalities](Diameter/UniformScales.lean) account for the full hierarchy. [Driver](Diameter/Driver.lean) includes the small-size branch.
* [Signed prices](Diameter/Price/PriceLevel.lean), [incident distances](Diameter/Near/End.lean), [subdivision](Diameter/Divide/Expansion.lean), [bands](Diameter/Bands/Period.lean), [phases](Diameter/Phase/Colors.lean) and [nested searches](Diameter/Many/Drive.lean) implement the extensions.
* [Builder](Diameter/Machine/Builder.lean), [lifting](Diameter/Machine/Lift.lean) and [emission](Diameter/Machine/Emit.lean) produce code and evaluation proofs. Logical witnesses and work annotations do not appear in the input. Applications pay for invoked closures. The kernel checks the generated proof terms. The final proofs are in [Solution](Solution.lean).

## Build and replay

Use Bash, Python 3.10 or later and the pinned [Lean 4.37.0](lean-toolchain) distribution on Linux. The [Lake manifest](lake-manifest.json) has no external packages. From the project directory containing `lean` run

```sh
sha256sum -c SHA256SUMS
python3 -B verification/check.py
LEAN_NUM_THREADS=2 bash verification/replay.sh
LEAN_NUM_THREADS=2 bash verification/tests.sh
```

The [replay script](../verification/replay.sh) builds the libraries and the independent Challenge, runs the statement and axiom audit, replays the solution in a fresh environment and checks the library. The final inventory enumerates reachable syntax for arithmetic inspection. It supplies no proof assumptions. The Challenge imports only Std and has exactly five intentional statement stubs. The default build and solution import none of them. The public proofs and their audited components use only `propext`, `Classical.choice` and `Quot.sound`.

For the standard sandboxed Comparator, use a Linux host supporting the Lake sandbox. From this Lean directory run

```sh
LEAN_NUM_THREADS=2 lake comparator --config comparator.json
```

The local comparison used a separately compiled Challenge under a fresh protected module name and solution exports. Comparator accepted all five statements, the axiom check and the Lean kernel check. The host restricted sandbox setup, so the export comparison ran without sandboxing. NanoDa, leanchecker-paranoid, lean4lean, con-leche and con-ron also checked the solution export locally. The last two used verified mode. These are local checks. No hosted Palomar outcome is claimed.

## Differential tests

The [test script](../verification/tests.sh) compiles the harnesses with the toolchain C compiler and runs fixed seeds. [Machine tests](../verification/tests/lean_machine.py) compare interpreted program outputs against independent breadth-first searches and Floyd–Warshall. Other tests check profiles, subdivision, band changes, phases, hub layers and [cut maps](../verification/tests/lean_compact.py). They cover zero lengths, missing directions, ties and label penalties. Some component stress tests deliberately exceed the small-input promise, for example using several hub layers. No empirical result certifies the asymptotic branch. The cutoff sends all practical sizes to the fallback in the uniform program.

The formalization includes [licence](LICENSE) and [reuse notice](NOTICE). Takuya Akiba is the author and responsible maintainer. The metadata record substantial AI assistance in construction, formalization, writing and verification.
