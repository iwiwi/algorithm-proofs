# Faster range mode queries in linear space

[![Hexagon: 2612.05441v1](https://img.shields.io/badge/Hexagon-2612.05441v1-4F46A5)](https://hexagonmath.org/2612.05441v1)

**A linear-space index answers exact online range mode queries in $O(\sqrt{n\log\log n}/\log^2 n)$ worst-case time.** The construction is deterministic and takes $O(n^{3/2}\log^2 n/\sqrt{\log\log n})$ time and $O(n)$ words in total.

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Lean theorem](lean/RangeMode/AgRangeMode.lean) · [Formal statement](lean/Challenge.lean) · [Verification guide](lean/README.md)

## Result

Preprocess a static array of $n$ word keys. Given a nonempty interval, return a key occurring there as often as any other. Any tie is valid. Each query may depend on earlier answers.

Write $L=1+\lfloor\log_2 n\rfloor$ and $J=1+\lfloor\log_2 L\rfloor$. All rows use $O(n)$ words. The times are worst-case upper bounds for exact online queries on unrestricted arrays.

| Method | Query time |
| :--- | ---: |
| [Krizanc, Morin and Smid (2003/05)](https://cglab.ca/~morin/publications/ds/rmq-njc.pdf), binary search | $O(\sqrt n\,L)$ |
| [Durocher and Morrison (2011)](https://arxiv.org/abs/1101.4068v1) | $O(\sqrt n)$ |
| [Chan et al. (2012), Theorem 7](https://doi.org/10.4230/LIPIcs.STACS.2012.290) | $O(\sqrt{n/L})$ |
| **[This work, Theorem 1.1](paper/main.pdf)** | **$O(\sqrt{nJ}/L^2)$** |

The new query bound is smaller than the 2012 bound by a factor of order $L^{3/2}/\sqrt J$. Direct preprocessing takes $O(n^2/B)$ time for $B=\Theta(\sqrt{nJ}/L^2)$. The paper separates preprocessing from query time and discusses the Boolean matrix multiplication reduction. The constants are very large. The bound leaves open a query exponent strictly below $1/2$.

## Proof idea

Put cuts every $B$ positions. From each cut, store the first $2B$ increases of the maximum frequency. This fits in linear space. If the table gives an exact interior count below the cap, two scans of the ends finish the query. Otherwise the winning key occurs often enough to be on a short global list.

Coarser grids group the remaining queries by frequency. A first attainment on one of these grids identifies a block containing a winner, unless an end block already contains one. The construction searches some candidates by indexed products. For the rest it intersects two lists with the keys of the specified block. This third list lets the search skip its most expensive passes. Every surviving candidate is scored by its actual count.

## Verify

Run in this directory with the [pinned Lean toolchain](lean/lean-toolchain), Python 3.10 or later, Bash and GNU coreutils.

```sh
sha256sum --quiet -c SHA256SUMS
bash lean/verify.sh --full
bash verification/test.sh
```

[`RangeMode.AG.range_mode`](lean/RangeMode/AgRangeMode.lean) proves the constructor and query guarantees for fixed finite programs with $20L$-bit words. Every bit pattern is allowed as a key. The constructor initializes memory. Each query preserves the retained prefix throughout, uses $O(B)$ extra words and restores the entire memory on return. The theorem includes adaptive reuse.

This source revision uses Lean 4.37.0 with no external packages. The paper records the original Lean 4.24.0 environment. The [independent statement](lean/Challenge.lean) and the [proved theorem](lean/Solution.lean) share the name `RangeMode.static_mode` in separate modules. The separate tests check small programs and construction components against direct calculations. They use reduced cutoffs and a reference answer at the high-frequency interface. The [Lean guide](lean/README.md) gives the quantifiers, test coverage and trust assumptions.

## Build and license

Run `bash paper/build.sh` with pdfLaTeX, Latin Modern, microtype, AMS, booktabs and hyperref. The bibliography is in the TeX source.

See the repository’s [Apache License 2.0](../LICENSE).
