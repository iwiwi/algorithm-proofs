# Exact planar diameter below the three-halves exponent

[![Hexagon: 2612.06591v1](https://img.shields.io/badge/Hexagon-2612.06591v1-4F46A5)](https://hexagonmath.org/2612.06591v1)

**A deterministic algorithm computes the exact diameter and every eccentricity of a connected simple embedded unweighted planar graph in $O(n^{3/2-1/2176})$ worst-case time.** The bound includes preprocessing and output.

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Lean theorems](lean/Solution.lean) · [Independent statements](lean/Challenge.lean) · [Verification guide](lean/README.md) · [Replay](verification/replay.sh)

## Prior work

Zheng and Prigan’s bound also applies to undirected unit-cost graphs. On this common input class, our algorithm reduces the exponent from $3/2$ to $3/2-1/2176$ while returning all eccentricities.

| Result | Planar graph inputs | Time for exact diameter |
| --- | --- | --- |
| [Fredslund-Hansen, Mozes and Weimann (2026), Theorem 2](https://arxiv.org/abs/2608.07187) | Undirected, unweighted | $\widetilde O(n^{8/5})$ |
| [Zheng and Prigan (2026), Theorem 1](https://arxiv.org/abs/2611.05019) | Directed, real weights, no negative cycles | $\widetilde O(n^{3/2})$ |
| **This work, Theorem 1.1** | Connected, simple, embedded, undirected, unweighted | **$O(n^{3/2-1/2176})$** |

Here $\widetilde O$ hides polylogarithmic factors. Section 1.1 of the [paper](paper/main.pdf) also compares bounds that depend on the diameter. The faster exponent here requires restrictions on the weights.

## Approach and scope

The algorithm groups consecutive boundary sites into fans. It compares rows of global distances without expanding all of them. Two counts of variation let many weight patterns share the same search for a farthest vertex. The proof accounts for paths that leave a region and enter it again.

The input includes a spherical rotation system with face labels and a cost for each direction of each edge. For nonnegative integer costs at most $W$, the saving from $3/2$ is $1/2176$ when $W^{6336}\le n$, $1/3328$ when $W^{1024}\le n$, and $1/6784$ when $W^{512}\le n$. Four further statements allow signed costs and missing arcs under different metric promises. See Theorem 1.2 for their exact scope. An unreachable ordered pair gives an infinite diameter.

Lean proves correctness and operation bounds for fixed programs on an exact integer machine with persistent sequences. Section 11 gives the separate word RAM and storage arguments. The construction has a very large fixed cutoff. The small-instance checks include tests of individual geometric routines.

Rebuild with `bash paper/build.sh` using pdfLaTeX with Latin Modern, AMS, mathtools, geometry, booktabs, microtype and hyperref. Run `sha256sum -c SHA256SUMS` in this directory to check the distribution. The [licence](lean/LICENSE) and [notice](lean/NOTICE) accompany the formalization.
