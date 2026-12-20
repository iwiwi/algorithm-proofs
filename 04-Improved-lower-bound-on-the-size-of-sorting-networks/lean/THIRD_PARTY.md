# Prior formalization

The source files here adapt parts of Anton Totomanov’s [SortForge proof library](https://github.com/sortforge/sortforge/tree/bcede3c534afaa8d2ba72cc9ba6fb08fbc5594ea/proofs), pinned at revision `bcede3c534afaa8d2ba72cc9ba6fb08fbc5594ea`. They have been reorganized into Lean modules and adapted to the present finite parameters.

| Local source | SortForge source or method |
| --- | --- |
| `Challenge`, `Coord.Network`, `Coord.Prune` | Comparator model and pruning from `ButterflyBarrierLB` |
| `Coord.Rat` | Rational arithmetic from `SplinePotential` |
| `Coord.SplitPrice*` | Finite probability, coupling, hypercontractivity, spectral estimates and pinning from the corresponding `SplitPrice` files |
| `Coord.Polygon`, `Coord.Spline*`, `Coord.Pool`, `Coord.Ranges` | Representation and tests adapted from `SplitPriceCert` and `SplitPriceSpline*`, with new table values and partitions |
| `Coord.Reduction` | Parts of `SplitPriceRun` and `SplitPriceLB`, with a different run hypothesis and constants |

The remaining files give the local inequalities, simultaneous construction, accounting for shared coordinates and assembly of the size proof. The following notice applies to the reused material.

```text
MIT License

Copyright (c) 2026 totomanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```
