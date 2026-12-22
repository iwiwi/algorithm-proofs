# Faster range mode queries in linear space

[Paper](../paper/main.pdf) · [Statement](Challenge.lean) · [Proof](RangeMode/AgRangeMode.lean) · [Solution](Solution.lean) · [Audit](Audit.lean)

## Verify

From this directory in a fresh copy, with Lean 4.37.0 on the path, run the following commands. There are no package dependencies beyond the pinned distribution. Use Bash, diff, GNU coreutils and Python 3.10 or later with assertions enabled.

```sh
lean --version
LEAN_NUM_THREADS=2 bash verify.sh --full
bash ../verification/test.sh
```

The paper records the original Lean 4.24.0 environment. This revision uses the Lean module system. The script runs `lake build` for the proof and checks the audit files below with automatic implicit arguments disabled and warnings treated as errors. Omit `--full` to skip just the final scan of all named theorems. For a shorter inspection after building, run these commands here.

```sh
lake env lean -DautoImplicit=false \
  -DwarningAsError=true Audit.lean
lake env lean -DautoImplicit=false \
  -DwarningAsError=true Dependencies.lean
```

The main theorem is [`RangeMode.AG.range_mode`](RangeMode/AgRangeMode.lean). [`RangeMode.static_mode`](Solution.lean) supplies the scale, its positivity and this theorem to the statement `RangeMode.StaticMode`. [Challenge.lean](Challenge.lean) imports only `Std` and states that proposition independently. It has a single intentional theorem hole. The proof never imports it. The script omits this stub for a strict text comparison of the [printed definitions](../verification/Print.inc) with full names and universes.

## Independent checks

In the same fresh checkout on Linux, with bubblewrap available, run the following additional check on trusted sources.

```sh
bash recheck.sh
```

[The script](recheck.sh) builds the two modules separately. A warning about the statement hole is expected only in `Challenge`. It replays `Solution` with `leanchecker --fresh`, exports both declaration closures, runs the bundled Lake Comparator with [comparator.json](comparator.json) and replays the solution export with `con-ron --verified`. The export targets include the primitives from the pinned Lake version. The statement and proof share the name `RangeMode.static_mode`. There are no unspecified definitions.

The build, export and standalone checks run locally outside a sandbox. Comparator normally sandboxes its kernel process. On a host unable to create Linux namespaces, `bash recheck.sh --inadvisably-no-sandbox` also disables this isolation for Comparator. Use that option only with trusted local sources and tools. These checks do not run the hosted workflow or establish registration. See [formalization.yaml](formalization.yaml) for scope and provenance.

## How to read the theorem

The two programs and positive integer constants $C,c,R$ precede the quantifier over arrays. Programs are finite lists of instructions. The theorem is an existence proof of uniform programs. Its construction uses fixed code fragments throughout. The release does not expand the enormous constants into a runnable full listing.

- `A` is any nonempty list of natural numbers below $2^{20L}$, where $L=1+\lfloor\log_2 n\rfloor$, $n$ is the list length and $J=1+\lfloor\log_2 L\rfloor$. Length, addresses and words have their usual unsigned interpretation. `RAM.Op.apply` specifies modular arithmetic, logical shifts, division, remainder and bit operations.
- `startPre` puts $n$ in register zero and the array in memory starting at address zero. Other cells and registers start at zero. `Finishes` counts the explicit halt. `Within` checks loads and stores at every step, including temporary accesses. Code and the fixed set of registers used by it have constant size.
- For the halted state `p` write $h$ for register zero. Preparation takes $P$ steps with $PB\le Cn^2$ and uses addresses below $Cn$. The retained length including the header is $h+1\le16385n$. Memory at all addresses from $h$ onwards is zero.
- A request uses registers $n,l,z,h$ and the halted memory, with other registers zero. `Exact` requires $0\le l<z\le n$ and membership in the slice of length $z-l$ starting at $l$. The returned key's count dominates every key's count. This corresponds to positions $l+1$ through $z$ in one-based indexing.
- Each request takes at most $T=cB$ steps and uses addresses below $h+T$. The prefix of length $h$ agrees at every step and all memory agrees on return. `Dialogue` covers every finite number of calls for every policy returning a legal request on every history. It passes the exact halted memory and updates the history, newest answer first.
- The [scale](RangeMode/AgTarget.lean) is positive. The inequalities $nJ\le RB^2L^4$ and $T^2L^4\le RnJ$ give $B=\Theta(\sqrt{nJ}/L^2)$ since $T=cB$ and $c>0$. Thus $P=O(n^{3/2}L^2/\sqrt J)$. This is an upper bound on time. The lower inequality concerns the scale alone.

## Proof map

| Declaration or file | Role |
| :--- | :--- |
| [`AG.ordinary_assembler`](RangeMode/AgRangeMode.lean) | Combines the [path rate](RangeMode/AgPathRate.lean) and [voting cost](RangeMode/AgEngineBuild.lean) with the actual writers for each layer. |
| [`AG.vote_build`](RangeMode/AgOrdinary.lean) | Selects [intermediate layers](RangeMode/AgStripWrite.lean) or the [last layer](RangeMode/AgRimWrite.lean). |
| [`AG.high_builder`](RangeMode/AgStackBuilder.lean) | Writes the prefix index and the layer stack, with separate temporary space. |
| [`AG.simple_init`](RangeMode/AgFineSetup.lean) | Verifies the low-frequency construction and its workspace. |
| [`AG.Assembler.direct`](RangeMode/AgOrdinaryService.lean) | Connects the size branches to the direct constructor. |
| [`AG.ordinary_online`](RangeMode/AgRangeMode.lean) | Includes [tail clearing](RangeMode/AgCleanup.lean) and repeated calls. |
| [`AG.scale_bounds`](RangeMode/AgLowerScale.lean) | Gives the two finite scale bounds including lengths below the cutoff. |

The instruction proof uses the [query implementation](RangeMode/AgAsk.lean), the [memory layout](RangeMode/AgImageLayout.lean), the [word recovery rules](RangeMode/AgRecoverWord.lean) and the [length guard](RangeMode/AgCutoff.lean). The size split is fixed before the input. Section 2 of the paper gives the cutoff explicitly. The finite initial segment uses a separate block program. The large branch handles saturation with the frequency layers. This theorem makes no accelerated preprocessing or general space tradeoff claim.

## Checks and scope

The default build reports 1,969 jobs. [The source audit](../verification/source.py) checks the 980 imported project modules and scans for trust markers. [The dependency check](Dependencies.lean) loads private proof bodies and follows `static_mode` through `AG.range_mode`. It checks selected dependencies through the direct constructor, query code and instruction semantics. It also checks the absence of dependencies on the search constructor, the earlier query fallback and the benchmark theorem. The traversal reaches 8,106 constants with the `RangeMode` prefix. The same audit also checks the axiom dependencies of 22,364 safe, total project declarations, including generated declarations.

Both advertised proofs print exactly `propext`, `Classical.choice` and `Quot.sound` under `#print axioms`. The [full scan](../verification/audit.py) checks the printed dependencies of 5,829 named theorems in the imported sources against this allowlist. The trust base is the pinned Lean kernel and standard distribution with those axioms. The scripts supplement the proof. No test output is imported as a proof or certificate.

The [construction checks](../verification/ordinary_check.py) compare small programs emitted by Lean with a separate Python interpreter and direct counting. They cover 93 preparations, 31,248 adaptive requests including 14,284 ties, and ten calls to a marker for the upper branch. They also check 162 balancing states, 2,585 packed fills and 1,046 packet cells, including zero padding. These tests initialize the memory tail explicitly after small preparation.

The [fine checks](../verification/fine_check.py) cover 80 arrays, 16,735 intervals and 5,970 saturated interiors. They test the rise rows, dispatch and end scans at reduced scales. On saturation the splice test supplies an independently counted interior mode. These tests do not run the full large-input program. Its correctness and cost are established by the Lean proof.
