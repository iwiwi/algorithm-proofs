# Algorithm proofs

How many comparisons does sorting require? These six papers study three settings. In comparison sorting, each answer can change the next comparison. A sorting network fixes every comparison in advance. In Shellsort, the choice of gaps determines which keys are compared during each pass.

## Results and verification

Open a project for the statement, prior bounds and reproduction instructions. Each PDF is built from the TeX source in its project directory.

| Project | Main result | Machine verification | Palomar | Hexagon |
| :--- | :--- | :--- | :--- | :--- |
| [01 · Comparison sorting](01-Comparison-sorting-with-polynomially-sublinear-excess/) · [PDF](01-Comparison-sorting-with-polynomially-sublinear-excess/paper/main.pdf) | Polynomially sublinear excess over $\log_2(n!)$ in the worst case | [Lean proof](01-Comparison-sorting-with-polynomially-sublinear-excess/lean/Sorting/Live/Theorem.lean) | [Verification passed][pal] | [2612.04591v1][hex] |
| [02 · Smaller networks](02-Smaller-sorting-networks-for-23-input-sizes/) · [PDF](02-Smaller-sorting-networks-for-23-input-sizes/paper/main.pdf) | Fewer comparators at 23 input sizes from 100 to 524,288 | [Finite checks](02-Smaller-sorting-networks-for-23-input-sizes/verify/finite.py) and [replay](02-Smaller-sorting-networks-for-23-input-sizes/verify/replay.py) | — | — |
| [03 · Shallower networks](03-Shallower-sorting-networks-for-35-36-45-and-49-inputs/) · [PDF](03-Shallower-sorting-networks-for-35-36-45-and-49-inputs/paper/main.pdf) | One layer saved at 35, 36, 45 and 49 inputs | [BDD](03-Shallower-sorting-networks-for-35-36-45-and-49-inputs/verify/bdd.py) and [independent check](03-Shallower-sorting-networks-for-35-36-45-and-49-inputs/verify/images.py) | — | — |
| [04 · Network size lower bound](04-Improved-lower-bound-on-the-size-of-sorting-networks/) · [PDF](04-Improved-lower-bound-on-the-size-of-sorting-networks/paper/main.pdf) | Leading coefficient raised from 1.4 to **1.4225** | [Lean proof](04-Improved-lower-bound-on-the-size-of-sorting-networks/lean/Coord/Bound.lean) | — | — |
| [05 · Network size upper bound](05-Improved-upper-bound-on-the-size-of-sorting-networks/) · [PDF](05-Improved-upper-bound-on-the-size-of-sorting-networks/paper/main.pdf) | Leading coefficient reduced from 6.927805 to **6.67** | [Conditional Lean proof](05-Improved-upper-bound-on-the-size-of-sorting-networks/lean/Lift/GridBound.lean) and [interval checks](05-Improved-upper-bound-on-the-size-of-sorting-networks/verify/walk.cpp) | — | — |
| [06 · Shellsort](06-Optimal-Shellsort-gap-sequences-for-48-to-74-keys/) · [PDF](06-Optimal-Shellsort-gap-sequences-for-48-to-74-keys/paper/main.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25436472) | All optimal reduced gap sequences for 48–74 keys | [Lean for 48](06-Optimal-Shellsort-gap-sequences-for-48-to-74-keys/lean/Solution.lean) and [computational proofs for 48–74](06-Optimal-Shellsort-gap-sequences-for-48-to-74-keys/verification/README.md) | — | — |

## License

[Apache License 2.0](LICENSE). Individual projects include attribution and license notices for third-party material.

[pal]: https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/50053062567
[hex]: https://hexagonmath.org/2612.04591v1
