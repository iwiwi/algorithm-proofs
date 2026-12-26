# Faster min-sum subset convolution by sharing rows

[![Hexagon: 2612.06592v1](https://img.shields.io/badge/Hexagon-2612.06592v1-4F46A5)](https://hexagonmath.org/2612.06592v1)

**All $2^n$ minima and their least witnesses take $O^*(2.80873497^n)$ time and $O^*(2.57998897^n)$ peak space.** A second algorithm uses $O^*(2^n)$ peak space and $O^*(2.851786^n)$ time. Both are deterministic worst-case bounds for arbitrary signed integer tables. The star hides a polynomial in the dimension $n$ and the input bit bound $b$.

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Lean theorems](lean/Solution.lean) · [Formal statement](lean/Challenge.lean) · [Verification guide](lean/README.md)

For every subset $S$ of an $n$-element set the output is

$$h(S)=\min_{T\subseteq S}\big(f(T)+g(S\setminus T)\big).$$

| Method | Time for all entries | Guarantee |
| :-- | --: | :-- |
| All submasks | $O^*(3^n)$ | Deterministic |
| [Björklund et al.](https://arxiv.org/abs/cs/0611101) for magnitudes at most $M$ | $O^*(2^n(M+1))$ | Deterministic |
| [Stoian, Corollary 2](https://arxiv.org/abs/2610.10282v2) | $O^*(2.9987^n)$ | Las Vegas expected |
| [Stoian, Corollary 2](https://arxiv.org/abs/2610.10282v2) | $O^*(2.9997^n)$ | Deterministic |
| [This work, Theorem 1.1](paper/main.pdf) | **$O^*(2.80873497^n)$** | Deterministic, $O^*(2.57998897^n)$ peak space |
| [This work, Theorem 1.2](paper/main.pdf) | $O^*(2.851786^n)$ | Deterministic, $O^*(2^n)$ peak space |

[Liu’s later bounds](https://hexagonmath.org/2612.01673v1) concern square min-plus matrix products. Section 1 of the paper compares the exponents and input models. The algorithms here use ordinary subset convolutions with integer polynomial coefficients.

## How rows can share a product

Color each element left, right or outside. A family of splits enforces prescribed counts of each color on a suffix. There, an ordinary subset convolution counts sums in a given residue class. On the prefix, fix the right set. Flipping left and outside positions lets a group of rows share one product.

A flip also tells us how to remove every unwanted term. On the flipped positions the contributing left set equals the receiving row’s outside set. This gives two lists to match. Deterministically chosen shifts control the number of matches. Sums of squared residuals certify exact counts, and bit refinement recovers each minimum.

The [digit algorithm](lean/Convolution/Ultra/Joint.lean) uses a factor of $b+1$ times a polynomial in $n$ on the record machine, at time and space bases $2.808735$ and $2.579989$. A [split at a chosen depth](lean/Convolution/Trade/Bound.lean) retains this factor at bases $2.858890$ and $2$. Accounting for physical addresses can add a polynomial in $n+\log(b+2)$.

## Verification

Lean measures space using budgets for constructing instruction results, including control costs. Temporary records created and discarded inside a primitive may escape this accounting. The cumulative execution allocation for `MSSC.additive_convolution` and the peak live workspace of local programs require separate arguments. The bounds below use the formal meter.

[`MSSC.streamed_convolution`](lean/Solution.lean) proves the simultaneous time and space bounds in Theorem 1.1, including witnesses. [`MSSC.batched_with_witnesses`](lean/Solution.lean) gives Theorem 1.2 with witnesses. The [verification guide](lean/README.md) explains all thirteen statements and the cost model. The [main program](lean/Convolution/Header/Complete.lean) takes only the two lists. It derives their dimension and bit bound and enumerates cuts directly through dimension 16. Its fast branch has very large constants and is intended for asymptotic analysis.

From this directory, with Lean 4.37.0, Python 3.11 or later and pdfLaTeX, run

```sh
sha256sum --quiet -c SHA256SUMS
bash lean/verify.sh --fresh
bash verification/test.sh
bash paper/build.sh
```

[Metadata](lean/formalization.yaml) records the sources and AI involvement. The project uses the [repository licence](../LICENSE).
