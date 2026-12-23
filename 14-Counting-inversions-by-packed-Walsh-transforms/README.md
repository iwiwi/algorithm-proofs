# Counting inversions by packed Walsh transforms

[![Hexagon: 2612.06590v1](https://img.shields.io/badge/Hexagon-2612.06590v1-4F46A5)](https://hexagonmath.org/2612.06590v1)

**A deterministic uniform word RAM counts inversions in $n\sqrt{\log n}\,(\log\log n)^{-1/4}2^{O((\log\log\log\log n)^2)}$ worst-case time and linear space.** All preprocessing is charged. It can return all counts of strictly larger earlier keys in the same time, including when keys tie.

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Lean theorems](lean/Fast/Main.lean) · [Independent statement](lean/Challenge.lean) · [Verification guide](lean/README.md)

## Result

Count exactly the pairs $i<j$ with $A[i]>A[j]$. For the comparison let $K$ and $H$ be the binary lengths of $n$ and $K$, respectively, using length one at zero.

| Deterministic word RAM method | Worst-case time as $n$ grows |
| :--- | ---: |
| [Chan and Pătraşcu, Corollary 2.1 (2010)](https://people.csail.mit.edu/mip/papers/invs/paper.pdf) | $O(n\sqrt K)$ |
| [Yin, Theorem 1 (December 17, 2026)](https://hexagonmath.org/2612.03386v2), every fixed $\eta>0$ | $O_\eta(n\sqrt K\,H^{-1/4+\eta})$ |
| **[This work, Theorem 1.1](paper/main.pdf)** | **$n\sqrt K\,H^{-1/4}2^{O((\log\log H)^2)}$** |

The explicit rate is little-o of every fixed-loss bound in the second row. The last two rows have the same limiting exponents and each uses a single algorithm. This compares the stated guarantees. The main exponent remains $1/2$.

[Theorem 1.2](paper/main.pdf) returns the total and the full inversion sequence simultaneously. [Corollary 11.1](paper/main.pdf) gives individual offline planar dominance and closed rectangle counts in the same time. The [Lean proof](lean/Fast/GReturn.lean) handles ties and repeated points. [Chan and Pătraşcu, Theorem 2.2 and Corollary 2.3](https://people.csail.mit.edu/mip/papers/invs/paper.pdf) gave $O(n\sqrt K)$ for individual answers. [Yin, Section 6](https://hexagonmath.org/2612.03386v2) gives a total for bichromatic dominance.

The basic machine uses $16(K+1)$-bit words and checked products, quotient and remainder. On words eight times as wide, the same inputs and time order need only addition, truncated subtraction, comparison, shifts and memory. The construction builds all arithmetic tables in linear time.

For rectangles, $n$ counts points and queries together. Each coordinate is an unsigned $16(K+1)$-bit integer. The program uses $128(K+1)$-bit words and the restricted instruction set above. It counts points with multiplicity in each closed box. Taking the lower corner to be the origin gives weak dominance.

## How it works

A batch spans several words, but its current digits fit in one word. A lookup gives the internal count, digit frequencies, and a stable permutation. Multiplying the frequencies by the preceding counts of larger digits accounts for pairs in different batches. Split records into pieces and transpose a matrix of blocks. Each word then holds one piece of every record and can apply the same permutation. Transpose back and join the pieces.

A packed Walsh circuit performs simultaneous exclusive-or shifts for the transpose. Its size bound uses a half-width change of basis, interpolation, exact correction from a few row combinations, and a recursion on weighted sums of transforms. Two commutators isolate a different letter of the alphabet in each block. Selecting that letter twice replaces a pair of expensive transforms. Keeping a second representation of the input lets many steps share one conversion. The RAM finds a circuit by exhaustive search. The construction is asymptotic and has very large thresholds.

For the inversion sequence, each record carries only a residue of the answer for its current strip. A scan updates one rotating counter per key. This gives enough accuracy to recover every answer even after repeated wraparound.

## Reproduction

With Lean 4.37.0, Bash, Python 3.10 or later and a C++20 compiler supporting 128-bit integer arithmetic, run from this directory in a clean copy.

```sh
python3 -I -B verification/audit.py contents
bash lean/verify.sh --fresh
bash verification/replay.sh
bash tests/run.sh --exhaustive
```

The [guide](lean/README.md) covers pinned dependencies, Comparator, test coverage and the arithmetic variants. Rebuild the PDF with `bash paper/build.sh` using pdfLaTeX, Latin Modern, geometry, AMS, microtype, booktabs, array and hyperref. The bibliography is included.

An OpenAI Codex agent developed the construction, paper, Lean proofs and tests in response to a human research request. See [provenance and sources](lean/formalization.yaml). The repository licence is Apache-2.0.
