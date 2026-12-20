# Checking the finite Shellsort results

These programs implement Sections 2–4 and 6 of the [paper](../paper/main.pdf). Run the commands from the [project directory](../README.md), one level above this file. The main check uses Python 3.10+, GNU Make and a 64-bit C++17 compiler with OpenMP, `__uint128_t`, population counts and bit scans. Zstandard is needed only for the detached archives. The GPU path is optional.

## What to verify

| Check | Scope | Required input beyond this directory tree |
|---|---|---|
| `tables.py` | Both printed tables, 53 attaining permutations and three 71-key examples | None |
| `replay.py --part upper` | Recompute all 53 maxima and state counts | None |
| `stream.py bundle` | Check the compressed and raw digests and replay the complete lower proof through a pipe | Detached archives and Zstandard |
| `replay.py --part lower` | Cover every reduced table, exclude every unlisted table and establish a lower bound for each tie | Raw streams from the detached supplement |
| `crosscheck.py --intervals cert` | Repeat the lower proof using another cost formula and check the interval partition inside every node | Same raw streams |
| `direct` | Independently check all four maxima for the suffix starting at 26, without pruning | None |
| `triples` | Verify the shared local price minima by direct enumeration of compatible triples | None |
| `replay.py --compare-forward --part upper` | Compare every stored forward cell on CPU and GPU, then evaluate the reverse recurrence | CUDA |
| [Lean project](../lean/README.md) | Both universal claims for 48 keys and a three-key demonstration | Pinned Lean toolchain |

A witness for a listed table establishes a lower bound on its maximum. A maximum for one table gives an upper bound on the minimum. At each size, the threshold in the exclusion proof is **one more** than the proposed optimum. The driver requires the entire exception list to agree, including the attained lower bounds. It independently checks that the upper calculation returns exactly that optimum for each exception.

## Reproduce on CPU

```sh
sha256sum -c SHA256SUMS
python3 -B verification/tables.py
make -C verification -j2
OMP_NUM_THREADS=6 python3 -B verification/replay.py --part upper
```

The default range is 48 through 74. Supplying one or more sizes selects their complete rows. For example, use `python3 -B verification/replay.py --part upper 48 64` to check six maxima. An upper-only run is sufficient to check the maxima of the listed tables. For every other table use the lower streams as well.

## Detached lower certificates

The [Zenodo dataset](https://doi.org/10.5281/zenodo.25436472) consists of 27 files `48.bin.zst` through `74.bin.zst`. Place them in `bundle/` or substitute their directory. The [compressed hashes](../data/zstd.sha256) identify the supplied archives. The [raw manifest](../data/certificates.tsv) records the cutoff, exact byte count, node count, witness count and SHA-256 of each raw stream. A checksum verifies the identity of the data. The exclusion proof replays all the data.

From the project directory, download just the 48-key certificate (about 20 MB) to try the checker.

```sh
mkdir -p bundle
curl -fLsS --retry 3 -o bundle/48.bin.zst https://zenodo.org/api/records/25436472/files/48.bin.zst/content
(cd bundle && grep '  48.bin.zst$' ../data/zstd.sha256 | sha256sum -c -)
```

For the full set (9.22 GB), use the filenames in the manifest. This command downloads one archive at a time.

```sh
mkdir -p bundle
while read -r digest file; do
  curl -fLsS --retry 3 -o "bundle/$file" "https://zenodo.org/api/records/25436472/files/$file/content" || exit 1
done < data/zstd.sha256
(cd bundle && sha256sum -c ../data/zstd.sha256)
```

### Stream from the archives

After `make -C verification`, run the [streaming driver](stream.py) for all 27 sizes or just a selected size. It checks the archive digest, pipes decompressed bytes through the raw hash and lower checker, compares the whole exception list and checks one attaining input per tie. Only the small checker reports use temporary files. No raw certificate is written.

```sh
# One size
python3 -B verification/stream.py bundle 48

# All 27 sizes (requires the full set)
python3 -B verification/stream.py bundle
```

This checks the lower half of the proof. Run `replay.py --part upper` as above for the maxima. The same lower checker is used in the alternative below.

### Keep the raw streams

```sh
(cd bundle && sha256sum -c ../data/zstd.sha256)
python3 -B verification/archive.py unpack bundle cert
python3 -B verification/replay.py --part lower --cert cert
```

`archive.py` requires the destination files to be absent. It verifies the raw sizes and digests before installing the results. A single-size replay takes less space. For example, with only `48.bin.zst` available use fresh directories and run

```sh
python3 -B verification/archive.py unpack bundle cert48 48
python3 -B verification/replay.py --cert cert48 48
```

To reproduce the compressed files from raw streams, the recorded run used Zstandard 1.5.5 with `-5 --single-thread`. Other versions can produce different compressed bytes. Check the raw hashes in that case.

```sh
python3 -B verification/archive.py pack cert repacked
(cd repacked && sha256sum -c ../data/zstd.sha256)
```

There is no dependency on the search that found these witnesses. To check everything on CPU after unpacking, omit `--part`.

```sh
OMP_NUM_THREADS=6 python3 -B verification/replay.py --cert cert
```

A successful full run ends with `27 sizes, 53 tables checked  [both]`. A nonzero exit, interrupted process, exhausted capacity or incomplete stream gives no conclusion.

## Optional further checks

[paths.py](paths.py) is a short executable version of Section 3. It orders the interchangeable chains, constructs a most expensive input for the resulting array through gap $g$, and follows each rank through the remaining passes. This is a direct check of the path formula on all 53 attaining permutations. For example, the path for `57B` at 64 keys gives $406+263-37-1=631$. Bounding all paths still requires the upper replay.

```sh
python3 -B verification/paths.py
```

The second lower checker [intervals.cpp](intervals.cpp) computes the insertion charge from the set of preceding ranks and writes each chain back in increasing order. It computes the inversion span from the inverse permutation. Each node corresponds to a half-open interval of codes with the smallest optional gap as the most significant bit. The checker verifies that the children tile the interval above its singleton left endpoint, in descending order. The roots are a permutation of all equal-width blocks.

```sh
make -C verification build/intervals
python3 -B verification/crosscheck.py --intervals cert
```

The CPU and GPU solvers use the same local price calculation. [triples.cpp](triples.cpp) checks it by a separate enumeration. It tests each implication on array positions and iterates over compatible left and right neighbors together. On the 31 supplied files this compares 21,628,160 compatible triples with a specified removal, giving 54,961 finite minima. It checks the infinite entries as well.

```sh
make -C verification build/triples
verification/build/triples data/prices/*
```

To reproduce the comparison of the two pruning bounds at 54 keys, use the same table `(21,11,9,4,1)` twice. The checks reproduce the 19,293,552 admissible projections, initial bound 520 and exact maximum 493. The first test alone expands 21,347,044 reverse masks. Using both expands 142,451.

```sh
OMP_NUM_THREADS=4 python3 -B verification/crosscheck.py --potentials
```

### An unpruned check for suffix A

The four tables ending in `A=(26,9,7,4,1)` have a separate [forward checker](direct.cpp). It implements the path argument of Section 3 directly. It shares no code with the reverse solver and uses none of the bounds of Section 4.

```sh
make -C verification build/direct
OMP_NUM_THREADS=4 verification/build/direct
```

All chains at gap 26 have length one or two. Form the groups of the exchange lemma. In a group of $k$ two-key chains, a threshold set consists of the rightmost $x$ starts and the rightmost $y$ ends, with $0\le y\le x\le k$. This gives $(k+1)(k+2)/2$ choices and $k(k+1)$ directed steps. In a group of singletons there are $k+1$ choices and $k$ steps. For a leading gap $n-1$, set aside the two affected chains. Their three choices apiece would yield nine pairs, but revealing position $n-1$ before 0 is forbidden. This leaves eight pairs and ten steps. Multiply the choice counts to get the number of states. For edges, sum each group's step count times all other groups' choice counts.

In every state the checker maximizes over the possible last positions revealed. It adds each position's full comparison cost at gaps 9, 7, 4 and 1 to the predecessor's value. The fixed cost $n-26$ and the optional initial comparison are added at the end. The table is filled in two parts. The row number encodes the high digits and the column number encodes the low digits. Decreasing a high digit lowers the number of revealed keys among these digits. Decreasing a low digit moves left in the same row. This gives a valid order with parallel rows at a fixed high-digit rank.

| Keys | Table | States | Transitions | Maximum |
|---:|:---|---:|---:|---:|
| 48 | A | 1,244,160,000 | 14,681,088,000 | 418 |
| 48 | 47A | 3,583,180,800 | 45,327,237,120 | 418 |
| 49 | 48A | 2,985,984,000 | 36,876,902,400 | 432 |
| 50 | A | 864,000,000 | 9,676,800,000 | 445 |

The single run took 121.90 seconds with a peak resident set of 7,148,648 KiB on the host described below.

### CUDA

Set `CUDA` and `ARCH` for the installation. The recorded build used CUDA 12.6 and an RTX 3090. The CPU handles the suffix starting with 26 in either mode. For the other suffixes the two forward and reverse implementations share the input data and the local potential calculation. Their state indexing, charge evaluation and reverse dictionaries differ.

```sh
make -C verification -j3 cuda CUDA=/usr/local/cuda ARCH=sm_86
OMP_NUM_THREADS=2 python3 -B verification/replay.py --cuda --cert cert
OMP_NUM_THREADS=4 python3 -B verification/replay.py --compare-forward --part upper
```

The second Python invocation computes a dense host table and a compact device table. It compares the packed charges and unweighted bounds and then the signed weighted bounds. It checks the correspondence of all indices, including zeros representing invalid states. This mode uses extra host memory. The default CUDA capacity of 120,000,000 states per layer covers all the recorded runs. Smaller devices can use the CPU implementation.

## Formats and implementation

- [optima.tsv](../data/optima.tsv) gives `n`, the maximum, decreasing gaps, the total number of expanded reverse masks and the largest layer. Counts include the full mask and omit the final empty mask.
- The [exceptions and input files](../data/optima) have one row per tie. In `.exceptions` the first integer is the attained lower bound and the rest are decreasing gaps. In `.upper` the fields are cost, comma-separated gaps in **increasing** order, then the zero-based ranks in array order. The [three extra examples](../data/examples71.txt) follow this last format.
- [check.cpp](check.cpp) reads a byte count $k$ followed by $k$ permutations of $n$ bytes at each visited node. The root masks are increasing, with bit $h-2$ selecting gap $h$. The visit order is the recursion of Section 2. Pruned branches have no encoded nodes. The reader requires a complete stream with no trailing byte. It simulates straight insertion including every stopping comparison.
- The [integer potentials](../data/prices) are indexed by size and first suffix gap. A file begins with $n,g,h$, guard or zero, and scale. The remaining signed entries run over the center residue and its shape and the next shape in turn, with the last index varying fastest. Bit $j$ of a shape marks chain index $j$. [prices.hpp](prices.hpp) checks the endpoint conditions and minimizes the local expressions. Only `69-21` uses a guard, at distance 56.
- [bounded.cpp](bounded.cpp) implements the projection and reverse calculation. [pricegpu.cu](pricegpu.cu), [rowmap.cuh](rowmap.cuh) and [card.cu](card.cu) implement the optional device kernels. The driver checks all reported rank sizes for consistency and compares the aggregate state counts for every tie.
- [tables.py](tables.py) prints the rows with `--show tex` or `--show markdown`. Without options it checks the printed versions, all inputs and the totals in the paper.

## Regenerating the Lean intervals

The 48-key proof builds without any detached inputs. To audit the provenance of its compact lower data, start with the raw stream `cert/48.bin` and choose a fresh output directory. The following reconstruction was tested byte for byte.

```sh
make -C verification build/cover
mkdir regen
verification/build/cover < cert/48.bin > regen/intervals
python3 -B verification/encode.py regen/intervals regen
diff -r lean/Shellsort/Blocks regen/Shellsort/Blocks
cmp lean/Shellsort/Cover.lean regen/Shellsort/Cover.lean
```

[cover.cpp](cover.cpp) converts the witness tree to 968,547 consecutive intervals. Each record has six little-endian bytes for the left endpoint followed by 48 ranks. [encode.py](encode.py) splits off the two winning singletons and emits the 60 source blocks for the remaining 968,545 intervals. Repeated witnesses can refer backwards within a block. Fresh witnesses use base-85 Lehmer ranks. The [Lean decoder](../lean/Intervals.lean) gives the exact format. The kernel checks the decoded data against its own model. The conversion code and the external verifier are outside the proof's trusted assumptions.

The upper table is regenerated by [Hints.lean](../lean/Hints.lean) and checked in [the Lean project](../lean/README.md#verify). No saved upper table is an input to either proof.

## Resources

Measurements were taken on a shared Intel Core i9-12900K with 16 physical cores, 24 hardware threads and 62 GiB of visible RAM. The optional accelerator was an NVIDIA GeForce RTX 3090 with 24 GiB of device memory. Builds used GCC 13.3 and CUDA 12.6, targeting `sm_86`. Elapsed times include Python startup and the checks of the attaining inputs. Single-host-process high-water marks are from GNU time.

| Replay | OpenMP threads | Seconds | Peak host KiB |
|---|---:|---:|---:|
| Lower streams, including raw SHA-256 | 1 | 542.79 | 26,360 |
| All upper bounds on CPU | 6 | 4,957.77 | 9,379,248 |
| Upper bounds with CUDA | 2 | 36.67 | 208,732 |
| CPU and GPU forward comparison plus reverse replay | 4 | 976.47 | 12,418,760 |
| Combined lower and CUDA-assisted upper replay | 2 | 496.21 | 208,576 |
| Second lower checker | 1 | 952.01 | 18,260 |
| Lower streams directly from archives, both digests | 1 | 527.11 | 27,052 |

For each of the first four rows we added the elapsed times of 27 separate invocations. The last three rows are each a single run through all sizes. Machine load and file caching varied. The combined time need not equal a sum of separate times. Host memory figures are maxima over individual processes, excluding filesystem caches. Device memory in the CUDA upper runs reached a sampled 10,570 MiB per process. Samples were taken with `nvidia-smi` about four times per second, so the instantaneous peak may be higher.

The [size-by-size ledger](../data/replay.tsv) records counts of reduced tables, strict exclusions, ties, expanded reverse masks and largest layers. The cutoff is the first disqualifying comparison count. The forward cell count is the number of dense host positions compared to the device representation across distinct projections for that size. It includes invalid entries. The two implementations agreed on both arrays at 8,254,989,078 positions in total. The four tables using suffix A have no GPU cells. Times in seconds and maximum resident sets in KiB use the prefixes `lower`, `cpu`, `cuda` and `compare` in the order of the first four rows above.

The streaming run used a sampled peak aggregate RSS of 39,304 KiB, including the decoder and checker. The total compressed payload is 9,221,548,325 bytes and the raw payload is 16,513,898,138 bytes. Holding both requires 25,735,446,463 bytes, plus filesystem overhead, the project and build products. The 54 files occupied 25,735,716,864 allocated bytes locally. The largest single raw stream is 2,096,238,735 bytes at size 70. The largest compressed file is 1,283,380,238 bytes. Archive creation and restoration with hash checks took 227.18 and 28.98 seconds. All restored streams compared byte for byte with the originals. Upper and lower replays keep their working state in RAM. The [Lean project](../lean/README.md#resource-measurements) has separate storage and memory requirements.
