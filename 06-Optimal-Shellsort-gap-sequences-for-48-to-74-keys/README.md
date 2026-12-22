# Optimal Shellsort gap sequences for 48 to 74 keys

[![Hexagon: 2612.05750v1](https://img.shields.io/badge/Hexagon-2612.05750v1-4F46A5)](https://hexagonmath.org/2612.05750v1)

[Michael Dokken (2026)](https://hexagonmath.org/2612.00609v1) determined the optimal Shellsort gap sequences for every input size **up to 47 keys**. **We extend this result to 74 keys.** For each of the 27 sizes from 48 to 74, we prove the minimum worst-case number of key comparisons and list every sequence that achieves it. We omit gaps at least as large as the input size because they make no comparisons.

**At 64 keys**, Dokken reported four candidate sequences, each with a known input requiring 631 comparisons. We prove that all four are optimal. None ever needs more than 631 comparisons, and every other sequence with gaps below 64 needs at least 632 on some input.

The computer-assisted proof covers all 27 sizes and all 53 optimal sequences, counting each size separately. For **48 keys**, an independent [Lean proof](lean/Solution.lean) establishes the minimum of **418 comparisons** and identifies both optimal sequences.

[Paper](paper/main.pdf) · [TeX source](paper/main.tex) · [All 53 sequences in full](data/optima.tsv) · [Verification guide](verification/README.md)

## Problem and result

For $n$ distinct keys, choose one gap sequence before seeing the input. How few key comparisons can Shellsort guarantee in the worst case? We call this minimum $T(n)$.

- **Gap sequences.** The gaps are strictly decreasing positive integers ending in 1. A *reduced table* is a gap sequence with all gaps below $n$. Each gap from 2 to $n-1$ is optional, giving $2^{n-2}$ reduced tables.
- **Comparison count.** At gap $h$, Shellsort runs straight insertion sort on each chain of positions $h$ apart. Count one comparison for each larger key shifted and one more if a smaller key stops the scan. Reaching the beginning of a chain costs no extra comparison. Index tests are free and there is no sentinel.

### All optimal gap sequences

Every optimal sequence in this range ends in one of four common suffixes. Read gaps from left to right in execution order.

```text
A=(26,9,7,4,1)      B=(21,11,9,4,1)
C=(32,11,9,4,1)     D=(30,11,9,4,1)
```

For example, the first row gives exactly two optimal sequences, `A` and `47A`. Written out, they are `(26,9,7,4,1)` and `(47,26,9,7,4,1)`. A prefix can also contain two gaps, so `(65,60,B)` means `(65,60,21,11,9,4,1)`.

| Keys | Minimum worst case | All minimizing reduced tables |
|---:|---:|---|
| 48 | 418 | A, 47A |
| 49 | 432 | 48A, B, 45B |
| 50 | 445 | A, 49B |
| 51 | 458 | B, 50B |
| 52 | 470 | B, 51B |
| 53 | 482 | B |
| 54 | 493 | B, 53B |
| 55 | 505 | 53B |
| 56 | 519 | B |
| 57 | 534 | 56B |
| 58 | 548 | 56B, C |
| 59 | 562 | 57C, 58C |
| 60 | 575 | C, 59C |
| 61 | 588 | 60C |
| 62 | 601 | 61D |
| 63 | 617 | D, 62D |
| 64 | 631 | 57B, 59B, 60B, 62B |
| 65 | 644 | 59B |
| 66 | 659 | B, 60B, 61B, (65,60,B), C, D, 65D |
| 67 | 674 | 66B, C, D, 65D, 66D |
| 68 | 689 | 67C |
| 69 | 705 | 56B |
| 70 | 719 | 68C |
| 71 | 734 | C, (69,67,C), (70,67,C) |
| 72 | 748 | 71D |
| 73 | 761 | D |
| 74 | 775 | 73D |

At 71 keys, adding either 67 or 70 to `C` alone loses optimality. Adding both restores it. The [three extra inputs](data/examples71.txt) give 735 comparisons for `67C`, `69C` and `70C` separately.

## Earlier results

| Date | Work | What was established |
|---|---|---|
| 21 Dec 2021 | [Ying Wai Lee](https://arxiv.org/abs/2112.11127v1) | Exact worst-case optima through 16 keys. |
| 6 Dec 2026 | [Michael Dokken](https://hexagonmath.org/2612.00609v1), [code and records](https://github.com/mkdokken/ShellSort/tree/main/worst_case) | Exact minima and all ties through 47 keys. At 47, only `46A` attains 405 comparisons in the worst case. |
| Checked 18 Dec 2026 | [Kazeshima](https://github.com/Kazeshima/solved-problems/tree/main/problems/shellsort-minimax) | Independent computational confirmation at 17 through 23, with Lean proofs for the certificate method and smaller claims. |
| Dec 2026 | [This work, Theorem 1.1](paper/main.pdf) | Exact minima and all ties from 48 to 74. The 48-key instance is also proved in Lean. |

Dokken's Section 2 counts the same executed key comparisons and lists gaps in ascending order. Section 5 confirms Lee's minima through 16 under that convention. Kazeshima explicitly includes stopping comparisons as well. The four candidates at 64 keys in Dokken's Section 6 are `57B`, `59B`, `60B` and `62B` in our notation. We found no earlier exact result for 48–74 keys in the public records checked through 18 December 2026.

These finite results leave the asymptotic gap between [Pratt's upper bound](https://ftpmirror.your.org/pub/misc/bitsavers/pdf/stanford/Stanford_CS_TR_Collection_2025-12-12/OCR/CS-TR-72-260-ocr.pdf) and the [Plaxton–Poonen–Suel lower bound](https://doi.org/10.1109/SFCS.1992.267769) open.

## How the proofs work

| Obligation | Argument and evidence |
|---|---|
| Exclude every other table | The [lower checker](verification/check.cpp) simulates input permutations. Large gaps leave sufficiently local inversions untouched, so one input can exclude an entire family of extensions. At each size it partitions all $2^{n-2}$ tables and leaves exactly the displayed exceptions. |
| Attain each listed value | [One input per tie](data/optima) costs exactly the stated number of comparisons. The [driver](verification/replay.py) checks the gap lists, validates each permutation and sorts it directly. |
| Bound every input for each tie | The [upper checker](verification/bounded.cpp) computes a maximum over paths that reveal keys by rank. It orders interchangeable chains and bounds the missing part of a path using counts and [integer potentials](verification/prices.hpp). It recomputes the dynamic programs from scratch. |
| Prove the first row in Lean | [Shellsort.optimal48](lean/Solution.lean) covers all $2^{46}$ reduced tables and all rank permutations. It checks an interval proof of exclusion and a different upper recurrence on 393,660,000 states. The proof uses neither the external checker nor its pruning tests as hypotheses. |

The first three checks constitute a computer-assisted proof for all 27 sizes. At 48 the kernel proof is independent of these external calculations. The results from 49 through 74 rely on the external checkers.

To see the rank calculation without running a dynamic program, [paths.py](verification/paths.py) reconstructs each attaining path. For `57B` at size 64, the baseline of 406 comparisons, the 263 extra comparisons at the last three gaps and savings of 37 and 1 at gaps 11 and 21 give $406+263-37-1=631$.

## Reproduce the checks

Run from this directory. Python 3.10 or newer suffices to check the tables and the 56 attaining or illustrative inputs. The archive commands below use Zstandard.

```sh
sha256sum -c SHA256SUMS
python3 -B verification/tables.py
python3 -B verification/paths.py
```

Recompute all upper bounds with a 64-bit C++17 compiler supporting OpenMP and 128-bit unsigned integers. The [verification guide](verification/README.md) also describes the CUDA implementation and an [unpruned calculation for the four tables ending in A](verification/README.md#an-unpruned-check-for-suffix-a).

```sh
make -C verification -j2
OMP_NUM_THREADS=6 python3 -B verification/replay.py --part upper
```

The [exclusion certificates on Zenodo](https://doi.org/10.5281/zenodo.25436472) contain 27 compressed files (9.22 GB, CC BY 4.0). Follow the [download instructions](verification/README.md#detached-lower-certificates) to fetch one size or the full set into `bundle/`. After the build above, run the [streaming checker](verification/stream.py) to check both [compressed](data/zstd.sha256) and [raw](data/certificates.tsv) SHA-256 digests and replay the proof without writing the raw files.

```sh
python3 -B verification/stream.py bundle
```

Alternatively, to keep the restored streams for further checks, use a fresh `cert/` directory.

```sh
(cd bundle && sha256sum -c ../data/zstd.sha256)
python3 -B verification/archive.py unpack bundle cert
python3 -B verification/replay.py --part lower --cert cert
```

The complete lower replay needs those files. Hashes alone cannot establish coverage. The upper checks, input checks, paper build and 48-key Lean proof are self-contained in this directory.

The 27 compressed files occupy 9.22 GB. Streaming the lower proof took 527.11 seconds. Keeping the restored streams uses another 16.51 GB. A complete replay from raw streams on a Core i9-12900K and RTX 3090 took 496.21 seconds including hashes. See the [measurements and hardware requirements](verification/README.md#resources) for the CPU-only run and the optional checks.

[Build and audit the Lean proof](lean/README.md#verify) with the pinned Lean 4.37.0 toolchain. There are no Git dependencies. The proof includes compact text certificates, and Lake builds the upper data locally. The optional [full axiom audit](lean/closure.py) also covers private helpers.

```sh
(cd lean && LEAN_NUM_THREADS=3 lake build Challenge Solution Shellsort.Demo &&
  lake env lean --trust=0 Audit.lean)
```

Build the [preprint](paper/main.pdf) with Bash, pdfLaTeX, Latin Modern, geometry, AMS packages, mathtools, booktabs, microtype, TikZ and hyperref. The [build script](paper/build.sh) runs three passes and checks the final log.

```sh
paper/build.sh
```

## Formalization and licence

The [formalization record](lean/formalization.yaml) describes the scope and review status.

The repository's root Apache-2.0 licence applies.
