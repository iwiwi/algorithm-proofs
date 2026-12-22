# Smaller sorting networks for 23 input sizes

[![Hexagon: 2612.05751v1](https://img.shields.io/badge/Hexagon-2612.05751v1-4F46A5)](https://hexagonmath.org/2612.05751v1)

[Paper (PDF)](paper/main.pdf) · [TeX](paper/main.tex) · [Construction](verify/generate.py) · [Full replay](verify/replay.py) · [Checksums](SHA256SUMS)

Theorem 1.1 gives 23 finite upper bounds on the minimum number of comparators. At 128 inputs the new network uses **1,403 comparators at depth 30**. The Young Merge list uses 1,405 at depth 29. A second improvement of two gates in a 32 × 32 merger propagates to larger squares. At 524,288 inputs our network saves 12,800 comparators against an earlier-component reconstruction, with nine more layers.

## Comparison

Size counts comparators. **Saved** is the reduction from the published size. Depth runs from the published network to ours. The last two columns compare against eight tighter baselines rebuilt from earlier components using the layouts in the paper. The comparisons make no claim of optimality or priority beyond the cited sources.

| Inputs | Published | New size | Saved | Depth (old → new) | Source | Rebuilt (depth) | Saved vs rebuilt |
| ---: | ---: | ---: | ---: | :---: | :---: | ---: | ---: |
| 100 | 1,035 | **1,031** | 4 | 32 → 32 | F | — | — |
| 112 | 1,201 | **1,197** | 4 | 33 → 31 | F | — | — |
| 128 | 1,405 | **1,403** | 2 | 29 → 30 | Y | — | — |
| 192 | 2,529 | **2,527** | 2 | 37 → 40 | F | — | — |
| 200 | 2,713 | **2,698** | 15 | 41 → 40 | F | — | — |
| 208 | 2,845 | **2,820** | 25 | 41 → 42 | F | — | — |
| 224 | 3,111 | **3,099** | 12 | 42 → 39 | F | — | — |
| 240 | 3,405 | **3,379** | 26 | 40 → 42 | F | — | — |
| 512 | 9,299 | **9,295** | 4 | 45 → 45 | Y | — | — |
| 761 | 16,104 | **16,052** | 52 | 60 → 60 | F | 16,084 (61) | 32 |
| 768 | 16,221 | **16,163** | 58 | — → 60 | F | 16,195 (61) | 32 |
| 1,024 | 23,037 | **23,035** | 2 | 57 → 61 | Y | — | — |
| 1,536 | 39,723 | **39,653** | 70 | — → 73 | F | 39,717 (74) | 64 |
| 2,048 | 55,963 | **55,917** | 46 | 70 → 75 | Y | — | — |
| 3,072 | 95,341 | **95,171** | 170 | — → 91 | F | 95,331 (89) | 160 |
| 4,096 | 133,133 | **133,119** | 14 | 84 → 90 | Y | — | — |
| 8,192 | 315,279 | **314,617** | 662 | 96 → 105 | C | 314,647 (96) | 30 |
| 16,384 | 732,807 | **731,731** | 1,076 | 112 → 119 | C | 731,765 (113) | 34 |
| 32,768 | 1,684,495 | **1,683,915** | 580 | 127 → 138 | C | — | — |
| 65,536 | 3,833,927 | **3,833,799** | 128 | 145 → 149 | C | — | — |
| 131,072 | 8,716,431 | **8,715,151** | 1,280 | 161\* → 165 | L | — | — |
| 262,144 | 19,638,983 | **19,616,373** | 22,610 | 178\* → 193 | L | 19,617,397 (185) | 1,024 |
| 524,288 | 43,943,311 | **43,850,475** | 92,836 | — → 215 | L | 43,863,275 (206) | 12,800 |

A dash leaves a depth unspecified or a reconstructed comparison unused. A star marks the depth measured by running the source generator. The [published figures](data/published.txt) use the following December 2026 sources.

* **F** covers Anton Totomanov's [SortForge records](https://github.com/sortforge/sortforge/blob/ee56ffc54d3c01e831dd446a7a3c6887c7933ec9/records/sorting/README.md) and [explicit network files](https://github.com/sortforge/sortforge/tree/ee56ffc54d3c01e831dd446a7a3c6887c7933ec9/records/sorting), including [112](https://github.com/sortforge/sortforge/blob/ee56ffc54d3c01e831dd446a7a3c6887c7933ec9/records/sorting/Sort_112_1201_33.json), [200](https://github.com/sortforge/sortforge/blob/ee56ffc54d3c01e831dd446a7a3c6887c7933ec9/records/sorting/Sort_200_2713_41.json) and [208](https://github.com/sortforge/sortforge/blob/ee56ffc54d3c01e831dd446a7a3c6887c7933ec9/records/sorting/Sort_208_2845_41.json). The records give the sizes at 768, 1,536 and 3,072.
* **Y** and **C** refer to Syed Ahsan Ghaffar's [Young Merge v1.0.0](https://doi.org/10.5281/zenodo.25304469), respectively the [small lists](https://github.com/Syed-ghaffar/young-merge/blob/49c62d67e1736aeb998a0eb6917d4d989a1a2550/sorting/README.md) and the [larger series](https://github.com/Syed-ghaffar/young-merge/blob/49c62d67e1736aeb998a0eb6917d4d989a1a2550/series/README.md).
* **L** refers to the bounds `h17`, `h18` and `h19` in the [formal source](https://github.com/Syed-ghaffar/young-merge/blob/49c62d67e1736aeb998a0eb6917d4d989a1a2550/compact_lean/Secondary.lean). At 524,288, `h19` uses the 23,103 bound for 1,024 inputs. The [generator](https://github.com/Syed-ghaffar/young-merge/blob/49c62d67e1736aeb998a0eb6917d4d989a1a2550/series/corners.py) uses 23,037 instead and gives 43,909,519 at depth 199. The difference is 512 × 66. Our list saves 59,044 against that output. The even tighter rebuilt comparison in the table uses a 2,048 × 256 rectangle.

## Reproduce all results

Use Python 3.9 or later with just the standard library. Run from this directory. The two replay commands perform the complete checks for the new networks and the reconstructed comparisons, respectively.

```sh
sha256sum -c SHA256SUMS
python3 -B -S verify/replay.py
python3 -B -S verify/replay.py --baseline
```

The last lines should read `Verified 23 new networks` and `Verified 8 reconstructions`. On one Linux run with CPython 3.12 the two checks took about 49 and 33 seconds, with peak resident memory about 1.52 and 0.76 GiB. Allow a few GiB. No network access, search, compiler or proof assistant is needed. Rebuild the paper separately with `bash paper/build.sh` and pdfLaTeX with Latin Modern, microtype, TikZ and the AMS packages.

## Explicit comparator lists

The eight smallest lists are in [networks/small](networks/small) and [networks/young](networks/young). Each JSON field `nw` is an ordered array of zero-based pairs. The [generator](verify/generate.py) writes any of the 23 lists as decimal pairs, one per line, or as a binary stream. Both endpoints are unsigned little-endian 32-bit integers in binary mode, with no header. The lower endpoint receives the minimum. The largest binary stream takes 350,803,800 bytes. The verifier normally streams all lists without writing them to disk.

```sh
python3 -B -S verify/generate.py 128 > pairs.txt
python3 -B -S verify/generate.py 8192 --binary > pairs.bin
python3 -B -S verify/replay.py --file 8192 pairs.bin
python3 -B -S verify/generate.py 761 --baseline > earlier.txt
```

To substitute a text list use `--text --file 128 pairs.txt`. An external file replaces that width in a full replay. The [new list manifest](data/lists.txt) and [reconstruction manifest](data/reconstructed.txt) each give width, comparator count, depth and SHA-256 of the uncompressed binary stream.

For the 128-input example see the [text list](networks/young/Sort_128_1403_30.txt), [JSON](networks/young/Sort_128_1403_30.json) and [Young Merge reference](networks/reference/Sort_128_1405_29.json). Run these small checks on their own if desired.

```sh
python3 -IB -S verify/short128.py
python3 -B -S verify/check.py
```

## Why the check covers all inputs

1. Thresholding commutes with comparison. On bits, sorting columns and rows leaves a Young diagram. The [short verifier](verify/short128.py) checks every column and row word and all 735,471 diagrams at width 128. The [comparison check](verify/check.py) identifies the two 55-to-54 replacements and checks both encodings and the older circuit.
2. The [finite checks](verify/finite.py) cover small and uneven grids, all necessary group counts, the auxiliary line sorters and both ends of each changed merger. They apply to the [small certificates](data). The `S` arrays sort lines, `Y` arrays merge diagrams, `J` arrays join sorted classes, and `M16` is the verified 16 × 16 merger. The two `prior` files supply older components. The `tail` files and `patch.json` give short replacements.
3. The [structural check](verify/structures.py) handles periodic merges, lifting by row residues, deleting seven wires, square recursion and terminal replacements. Sections 3–6 of the paper prove the coverage and composition rules. For the 12-row rebuilds use the 145-gate quarter and earlier 192-wire sorter. For the large rectangles revert the 32 × 32 change and the later end edits and use the older line lists.
4. [Replay](verify/replay.py) checks the generator against this separate expansion gate by gate, including both ends of the streams. It checks endpoint legality, size, depth and the digest. The proof uses exact finite computations together with the arguments in the paper. There is no Lean claim for these lists.

See the [attribution and license notices](THIRD_PARTY.md) for reused ingredients and changes.
