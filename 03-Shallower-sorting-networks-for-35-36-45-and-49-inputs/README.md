# Shallower sorting networks for 35, 36, 45, and 49 inputs

[![Hexagon: 2612.05752v1](https://img.shields.io/badge/Hexagon-2612.05752v1-4F46A5)](https://hexagonmath.org/2612.05752v1)

**Fifteen layers suffice on 35 and 36 wires, seventeen on 45 wires and eighteen on 49 wires.** Each construction saves one layer relative to the corresponding entry of Dobbelaere’s December 2026 table.

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [BDD checker](verify/bdd.py) · [Independent checker](verify/images.py) · [Reproduce the checks](#reproduce-the-checks)

## Problem and result

A sorting network fixes a sequence of parallel layers before seeing the keys. In one layer a wire may participate in at most one comparison. Write $D(n)$ for the smallest number of layers that suffices to sort $n$ keys, with no restriction on the number of comparators. Theorem 1.1 gives

$$
D(35)\le 15,\qquad D(36)\le 15,\qquad D(45)\le 17,\qquad D(49)\le 18.
$$

The comparison uses the shallowest network at each width in [Bert Dobbelaere’s extended list of December 12, 2026](https://github.com/bertdobbelaere/SorterHunter/blob/96e784d9736f0b83e18eec700bb753a74ec03fc6/sorting_networks_extended.html). Size counts comparators.

| Wires | Prior depth | Depth here | Prior size | Size here | Extra comparators | Layer list |
|---:|---:|---:|---:|---:|---:|:---|
| 35 | 16 | **15** | 220 | 234 | +14 | [35-15.net](data/35-15.net) |
| 36 | 16 | **15** | 228 | 243 | +15 | [36-15.net](data/36-15.net) |
| 45 | 18 | **17** | 324 | 343 | +19 | [45-17.net](data/45-17.net) |
| 49 | 19 | **18** | 365 | 387 | +22 | [49-18.net](data/49-18.net) |

The [February 2022 list](https://github.com/bertdobbelaere/SorterHunter/blob/2fafa93e972b96e113cc6390720a88a2150bed9b/sorting_networks_extended.html) already attained these four prior depths. Later constructions reduced the sizes. The December list credits the 45-wire entry to Justin Lyson and the 49-wire entry to [Abdullah Baig](https://doi.org/10.5281/zenodo.24868884), building on work by Brian Pursley.

## Reading the proof

Each ASCII file gives one layer per line. A pair `i,j` with $0\le i<j<n$ sends the minimum to wire $i$ and the maximum to wire $j$. Unused wires keep their values. The four files are the source for both checks and for the illustrated lists in Appendices B–E.

Every comparison preserves the multiset of keys, including repeated keys. If two outputs were inverted with $u>v$, replacing every input $x$ by the bit $[x>v]$ would preserve that inversion because thresholding commutes with minimum and maximum. It therefore suffices to check Boolean inputs.

* **Section 2 and Appendix A** give the complete ordered binary decision diagram (BDD) checker. It computes every output function and checks that wire $j$ is one exactly when at least $n-j$ inputs are one.
* **Sections 3–5** give an independent calculation with sets of reachable words. For 35, 36 and 45 wires, separate components keep the largest product to expand at 112,896, 141,120 and 545,832 words, respectively. For 49 wires, row and column sorts leave 2,275 possible column-height tuples. The second checker reconstructs the 157 merge gates and also applies the scheduled merge directly to every such word.

Both programs check wire bounds, orientation, disjointness, depth and size. These computer-assisted proofs rely on the code and its execution environment. No solver, search log or external certificate is needed.

## Reproduce the checks

From this directory, run the following command with Python 3.10 or newer, a POSIX shell, `sha256sum` and `diff`.

```sh
./verify.sh
```

The [script](verify.sh) checks [SHA256SUMS](SHA256SUMS) and compares the full output against [verify/expected.txt](verify/expected.txt). It exits with a nonzero status on a mismatch. To run either check on its own, only the four data files, the corresponding program and the Python standard library are needed.

```sh
python3 -I -B verify/bdd.py
python3 -I -B verify/images.py
```

| Wires | BDD nodes, including terminals and targets | Distinct final sorted words |
|---:|---:|---:|
| 35 | 832,561 | 36 |
| 36 | 1,205,749 | 37 |
| 45 | 1,011,254 | 46 |
| 49 | 287,618 | 50 |

The second checker tests equality with the entire set of sorted words. The counts above summarize the runs. On x86-64 Linux with CPython 3.12.3 and GNU `time`, three runs per program gave the following measurements for all four networks together.

| Program | Median elapsed | Largest peak RSS |
|:---|---:|---:|
| `bdd.py` | 9.21 s | 511,040 KiB |
| `images.py` | 1.61 s | 23,924 KiB |

## Rebuild the paper

The [build script](paper/build.sh) uses Python 3, pdfLaTeX and the packages in the [preamble](paper/main.tex), including Latin Modern, AMS, mathtools, microtype, booktabs, TikZ and hyperref. It creates the [illustrated lists](paper/render.py) in a temporary directory and reads the [bibliography](paper/references.tex) and checker directly. TeX Live 2026 was used for the supplied PDF.

```sh
pdf=03-Shallower-sorting-networks-for-35-36-45-and-49-inputs.pdf
./paper/build.sh "$pdf"
python3 -I -B paper/check_print.py "$pdf"
```

The optional [print check](paper/check_print.py) needs Poppler’s `pdftotext`. It compares the printed Python syntax tree, layer numbers, counts and full lists with the source files. Omitting the argument checks [paper/main.pdf](paper/main.pdf). Running the build script without an argument replaces that PDF. The manifest covers the supplied PDF bytes, which can depend on the TeX distribution.

## License

The project uses the repository’s [Apache License 2.0](https://github.com/iwiwi/algorithm-proofs/blob/06613513039a31efdceda39b2d30078463afa3c1/LICENSE).
