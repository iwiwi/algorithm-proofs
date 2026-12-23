# Running the scheduler and its tests

Use the project directory containing `paper/`, `lean/`, `example/` and `verification/` for all commands on this page. The [proof guide](../lean/README.md) covers clean Lean replay, Comparator and the local policy checks.

## Python example

Use Python 3.10 or later with assertions enabled and the standard library. The following example has count sequence 2, 2, 3, 2, 3. The list is in reverse greedy order.

```sh
PYTHONPATH=example python3 -B - <<'PY'
from schedule import Scheduler

s = Scheduler([(3, 0, 3), (4, 1, 4)])
print(s.answer)
print(s.insert(5, 2, 5))
print(s.insert(6, 3, 5))
print(s.selected())  # [(6, 3, 5), (4, 1, 4), (3, 0, 3)]
print(s.erase(3))
print(s.insert(3, 0, 1))
PY
```

A triple is a handle, a start and a finish. The two time coordinates share an order, and handles have their own order. Only `<` is needed on these keys. Invalid lengths and duplicate handles raise `ValueError`. Erasing a missing handle raises `KeyError`.

[Scheduler](../example/schedule.py) maintains the cached answer and renews the index. [Labels](../example/labels.py) stores the three tickets of each job, translates changes to integer writes and maintains the packed 2–3 trees for optional listing. [Tree](../example/tree.py) coordinates the spatial tree, the time versions and the request calculation using unchanged subtrees. [Frontier](../example/frontier.py) handles historical responses, [samples](../example/samples.py) implements sparse overlays and [circuit](../example/circuit.py) evaluates a separate scalar index used only in tests. The example uses persistent [AVL trees](../example/ordered.py) and compresses unary paths in the scalar index. It omits redundant writes during relabeling by default. Use `Scheduler(initial, literal=True)` to exercise the full script.

## Independent tests

```sh
python3 -B verification/check.py
python3 -B verification/blocks.py
python3 -B verification/scalar.py
python3 -B verification/frontiers.py
python3 -B verification/online.py
```

Allow several minutes for the full set. The tests use fixed seeds. [Reference](reference.py) directly scans integer jobs and can materialize all values on a period. The subset oracle in [check.py](check.py) tests depth at every input start, which includes the start of any increase in depth.

| Test | Main comparisons |
| --- | --- |
| [check.py](check.py) | All 8,008 multisets of up to six occurrences from the ten positive intervals on five points. All 397,825 subcollections, 255,255 pairs of input residues and the example with coalescing first paths. One tour of all 16,464 directed legal edits on four handles and four times, including 158,184 subset checks. The tour updates the integer index and the listing tree separately. |
| [blocks.py](blocks.py) | Static summaries by ordered scans on 3,603 blocks. Both ways of joining three subblocks agree with the direct table. The two-input action agrees with direct scans on 375,363 pairs, including widely separated turns. |
| [scalar.py](scalar.py) | A dense, instrumented scalar index. Mixed composition and minimum, repeated overwrites, forward and inverse samples, and the potential. |
| [frontiers.py](frontiers.py) | Recompute the historical maps on every residue, checking the comparison sets, repairs and release bounds at changed sites. |
| [online.py](online.py) | Persistent dictionaries, sparse scalar index, subtree fees, concentrated relabeling, 6,144 sequence joins, output-sensitive visits on 4,096 jobs, opaque keys, adaptive updates, reuse, alternating edits, growth, shrinkage and renewal. |

These tests exercise a readable implementation and independent oracles. The formal theorem concerns [the four Lean-defined programs](../lean/Two/Cache.lean).

## Direct execution and optional instruction simulator

The proof includes a [guarded interpreter](../lean/Two/Interpreter.lean) and a [driver](../lean/Two/Driver.lean). To run the actual empty instance, including the count, the listing and all delivery charges, use the pinned Lean toolchain.

```sh
(cd lean && LEAN_NUM_THREADS=2 lake build emit && .lake/build/bin/emit --empty)
```

This prints `0 899867 125`. The first number is the answer. The second is startup including the count. The last is the additional listing charge. Ordinary direct interpretation becomes very expensive even for one live job.

For further small examples use Python, Lake and a C++20 compiler with 128-bit integer support, such as GCC on 64-bit Linux. Keep assertions enabled. Allow several GiB for the build and simulation.

```sh
export LEAN_NUM_THREADS=2
python3 -B verification/program.py
```

[Emit.lean](../lean/Emit.lean) exports a postorder instruction table, sharing identical subprograms. [program.py](program.py) checks its SHA-256, compiles [machine.cpp](machine.cpp), simulates the empty and one-job cases and checks counts and listings by exhaustive enumeration. The empty charges are compared with direct Lean execution. Memoization returns a stored value **and its full charge**. The simulator represents dictionaries by ordered maps and calculates trie charges from the encoded keys. It uses nonnegative signed 64-bit symbols, checked arithmetic strictly inside the signed 64-bit limits, 192-bit charges and a bounded table of live values. It is intended for tiny legal examples only. The exporter, simulator and finite tests are outside the proof dependencies.

The following commands reuse a table. The last two tests can take minutes to hours. The second includes a three-way overlap created by a non-renewing insertion.

```sh
(cd lean && .lake/build/bin/emit) > program.txt
python3 -B verification/program.py --table program.txt --long
python3 -B verification/program.py --table program.txt --insert
```

The simulator also accepts the path to this table as its sole argument and reads requests from standard input. Start each history with `init m` followed by `m` triples. Use `+ i l r` to insert and `- i` to erase. For each state it prints the count, the initialization or edit charge including the count projection, the listing charge, then the selected triples. These simulation rows exclude external delivery. For the empty case the two charges are `899803` and `93`, with 32 units each to add for input, count and listing delivery.

The simulator uses width one. On the overlap insertion its charge through the count projection is 29,413,660,036. The compiled program has large costs even on tiny instances. Neither simulator time nor Python running time measures the asymptotic bound proved in Lean.
