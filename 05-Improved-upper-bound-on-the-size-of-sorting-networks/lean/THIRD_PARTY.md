# Prior formalization

The source files here adapt parts of Anton Totomanov’s [SortForge proof library](https://github.com/sortforge/sortforge/tree/bcede3c534afaa8d2ba72cc9ba6fb08fbc5594ea/proofs), pinned at revision `bcede3c534afaa8d2ba72cc9ba6fb08fbc5594ea`. They have been reorganized into Lean modules and adapted to the present finite parameters.

Each adapted file credits its source in the header. The local name drops the initial `Lift.` to give the corresponding file in SortForge. The changes include adjusting the transfer parameters, separating the cover assumptions from their proofs and retaining the elementary model, probabilities and wire operations needed by the new tree.

| Files under `Lift/` | Material used |
| --- | --- |
| `SubQuadraticSort`, `SubtreeBudget*`, `DarbouxLog` | Boolean model, finite sums and probabilities, matching trees, wiring and logarithm bounds |
| `PolarSweep*` | Approximate sorting on a prescribed family |
| `ReserveSweep*`, `ReserveLift*` | Gather, reserves, sweeps, windows and transfer to arbitrary input widths |

The other files develop the conditional reduction with three layers of image counting, a cut at unequal depths, its cost and cover, the final assembly, conversion from the grid prices, the reduction to finite tests of data on rectangles, and directed arithmetic bounds for the finite series used in both verifiers. The following notice applies to the reused material.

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
