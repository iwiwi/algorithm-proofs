# Independent checks

Every rectangle test uses [oracle.py](oracle.py). It filters the original one-based points in index order and computes the best length ending at each retained value by checking every earlier value. A maximum over an empty list is zero. No solver, profile or sharing code enters the oracle.

Run the commands here from this directory. The short checks require Bash and Python 3.10 or later with assertions enabled.

```sh
bash test.sh
```

This checks the worked example, the three enumeration examples and every permutation and rectangle up to size five with ordinary guides, accelerated comparisons, two-moment searches, forced collisions and chain recovery. Try the worked rectangle, an empty intersection and a singleton directly with

```sh
python3 -B - <<'PY'
from guide import Index
from accelerated import Accelerated
from moments import WindowIndex
for build in [Index, Accelerated, WindowIndex]:
    solver = build([3, 4, 11, 12, 1, 5, 8, 9, 10, 7, 2, 6])
    print([solver.ask(q) for q in [(5, 11, 1, 8), (5, 5, 2, 9), (7, 7, 8, 8)]])
PY
```

Each line should be `[3, 0, 1]`. The interface assumes legal inputs. Use closed endpoints in the order $l,r,a,b$.

## Exhaustive and adversarial checks

```sh
python3 -B examples.py
python3 -B check.py --through 8 --internal 6 --stress
python3 -B check.py --mode accelerated --through 6 --internal 6 --stress
python3 -B check.py --mode packet --through 7 --internal 6 --stress
python3 -B check.py --mode collisions --through 7 --internal 6
python3 -B check.py --mode reporting --through 7 --internal 5 --stress
```

- [guide.py](guide.py) implements the ordinary index. By default [check.py](check.py) cycles through the four parameter choices by permutation. Use `--mode batch`, `middle`, `quick` or `wide` to use one throughout. Through size eight, there are 56,553,235 exhaustive answers including 16,202,212 empty intersections.
- [accelerated.py](accelerated.py) shares the ordinary construction and separately builds the row cells and ranked strings. It checks its clipped comparisons against direct tree comparisons. Through size six there are 347,155 answers including 103,012 empty intersections.
- [moments.py](moments.py) builds the threshold search. It uses large integers as bit strings, prepares each location separately and coalesces identical vectors. The proved construction sorts by location, keeps repeated entries and charges each tree operation. In the Python checks, `--mode collisions` forces eight-position windows with one level of partial ranks. Every pair with equal moments is checked for vector equality. Through size seven there are 4,298,515 exhaustive answers including 1,256,452 empty intersections.
- [reporting.py](reporting.py) tests chain recovery using a variant of Section 12. It stores a string at each jump and remembers the last jump at or before the cap. The Lean program keeps a string for each cap and splices where the new score first wins strictly. The test checks the recovered indices, order and values. It checks the number of returned points against the length algorithm and the oracle.
- Up to the internal limit the ordinary guide checks every padded row and column against a direct maximum over the sites. The stress suite uses sizes up to 257 around powers of two. It includes sorted, reversed, shifted, interleaved, blockwise reversed and seeded random permutations. The rectangles include repeated full grids, nearly identical large ranges, single values and singleton index ranges.
- [examples.py](examples.py) checks the table for all 272 row and column choices. It also checks the quadratic restriction construction by direct dynamic programming and the adjacent winners by patience sorting and a scan over all sites. It tests the threshold formula at every cap for four sizes.

Use `--mode star` or `--mode accelerated-star` for the variants with an iterated logarithm. The two-moment Python index uses that schedule by default.

The mathematical cost analysis concerns the [word programs](../lean/Solution.lean). These Python checks use native dictionaries and may do extra work for validation. The longer sweeps can take hours. Forced collisions can require more than 4 GiB at stress size 255. The command above uses only the exhaustive cases for that mode.

## Running the programs built in Lean

These commands also need the [pinned Lean](../lean/lean-toolchain), Lake and a C++20 compiler selected by `CXX` (default `c++`). Start small.

```sh
bash test.sh source all --through 3
bash test.sh word batch --through 1
```

The argument `all` runs fifteen programs in sequence. Every program except `batch` and `slabs` runs setup once per permutation and restores the prepared state after each question.

| Name | Program |
| --- | --- |
| `batch` | Cold batch |
| `slabs` | One cold width request followed by the jobs of Section 13 |
| `static`, `middle`, `quick`, `wide`, `star` | Ordinary static settings in Table 3 and Section 6.2 |
| `accelerated`, `accelerated-star` | Ranked comparisons with regular and star scheduling |
| `packet-regular`, `packet` | Two moments with regular and star scheduling |
| `capped` | Constant query setting with $d=4$ |
| `report-regular`, `report`, `report-capped` | Emit chain values using the regular, star and fixed $d=4$ settings |

Each run uses a clean scratch directory. Larger examples include

```sh
bash test.sh source all --through 5
bash test.sh source slabs --through 5 --stress --stress-through 16
bash test.sh source report --through 5 --stress --stress-through 16
bash test.sh word report --through 2 --digits
bash test.sh source accelerated --through 6 --stress --stress-through 129
bash test.sh word all --through 3 --digits
bash test.sh word wide --through 2 --radix-case --digits
```

[Export.lean](Export.lean) serializes each expression used as a witness in the proof. For example, from the Lean directory after `lake build`, run

```sh
lake env lean --run ../verification/Export.lean word accelerated
```

- The [source interpreter](interpreter.cpp) reads prefix syntax. It interns pairs, compares full keys even on hash collisions, counts source expression visits and restores its tables after each independent query. [check_program.py](check_program.py) splits the cold batch into lists of size at most $n$.
- [slabs.py](slabs.py) controls both interpreters for the smaller offline workspace. It verifies the reported width, dispatches stable chunks of up to that many queries, checks the job count and compares the original-order answers with the oracle. Step counts here count the worker calls only. The theorem adds the scan and dispatch charges.
- The [word interpreter](words.cpp) reads the width offset and slope, uncompressed code mass, entry points and a table of instructions. It independently recomputes the mass and uses the specified word width to configure the program. It executes both stacks, radix paths, allocations and temporary edits. It uses sparse storage for zero cells, counts the permanent log and keeps the actual query log for undo. It checks the number of transitions against twice the number of visits minus one. [check_words.py](check_words.py) verifies the radix settings and charge using the **longest observed** query. The [formal reserve](../lean/Challenge.lean#L633) bounds every legal length query before any arrives. The [reporting programs](../lean/Challenge.lean#L660) reserve extra workspace for a full-length output. For these programs both interpreters return the emitted values to the oracle, which checks membership, subsequence order, strict increase and optimality.
- By default the word interpreter simulates each transition. The optional `--digits` mode recognizes the complete instruction trees of the two radix routines. It executes these loops directly and adds the counts from their individual paths. This is a faster empirical cross-check. Compare the cumulative transition counts with the default mode on small sizes.
- The C++ interpreters have finite native limits. They are for small instances. The word interpreter guards arithmetic at the stricter 64-bit host limit even though the programs use wider words. The optional radix case exercises four-way rows on a reversed permutation of length 31. The two-moment word runs can require hundreds of billions of simulated transitions through size two. Even with `--digits`, size three can require several gigabytes. On the source interpreter, the two-moment variants can also require several gigabytes by size 31. Use `--stress-through 16` or omit `--stress` for these programs on a shared host.

All checks here are empirical. The [Lean proof and kernel checks](../lean/README.md#verify) are independent of the interpreters, exporter and test outputs.
