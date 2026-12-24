# Polylogarithmic updates for two-machine interval scheduling

[![Hexagon: 2612.06588v1](https://img.shields.io/badge/Hexagon-2612.06588v1-4F46A5)](https://hexagonmath.org/2612.06588v1)

**We maintain the exact two-machine optimum in deterministic $O(\log^8 n)$ amortized time per insertion or deletion at logarithmic arithmetic width.** With quadratic bit charges, the bound is $O(\log^9 n)$. A projection returns the count. With $s$ live jobs, a separate traversal lists an optimal subset of size $a$ in $O(1+a\log(2+s/(a+1)))$ worst-case time.

[Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Lean theorem](lean/Solution.lean) · [Challenge](lean/Challenge.lean) · [Verification guide](lean/README.md) · [Example](example/schedule.py)

## Result

An insertion supplies a free handle and a half-open interval $[\ell,r)$ with $\ell\lt r$. Deletion specifies a live handle, which can then be reused. Intervals can touch, nest or coincide. A selection is feasible exactly when no point is covered more than twice.

Start with $m$ jobs, make $q$ edits and let $n$ be the largest number of live jobs. In asymptotic bounds, $\log x$ means $\log_2\max\{2,x\}$. Put $L=2+\lfloor\log_2(n+1)\rfloor$ and $\Lambda(s,a)=1+a(1+\lfloor\log_2\max\{1,s/(a+1)\}\rfloor)$. Absolute constants $k$ and $C$ work for all ordered alphabets and all legal histories, including adaptive edits. The algorithm needs no capacity bound. The same programs work at every arithmetic pricing width $1\le w\le L$.

| Operation or resource | Bound in [Theorem 1.1](paper/main.pdf) |
| --- | --- |
| Initialize and report | $k(m+1)L^6/w$ |
| Total including initialization, edits, resizing and all counts | $k((m+1)L^6+qL^9)/w$ |
| Read and deliver a count | $1+16L$ worst case |
| List an optimal subset of size $a$ | $C\Lambda(s,a)$ additional work in the worst case |
| Peak space charge | $k(n+1)L^9/w$, plus at most $C(2n+1)$ for listing |

**The amortized edit charge is $O(L^9)$ at width one and $O(L^8)$ at width $L$.** An integer operation on $b$ total operand bits costs $\max(b,\lfloor b^2/w\rfloor)$. Width does not discount trie traversals, copies or delivery. Ordered symbols have unit comparison cost. The peak charge counts all work in the live arenas. The constants can be very large, and a single edit can require rebuilding.

## Proof idea

[Gawrychowski and Pokorski](https://arxiv.org/abs/2203.14310v2) give an exact two-machine bound of $\widetilde O(\sqrt N)$ per operation for $N$ operations. [Akiba](https://hexagonmath.org/2612.05435v1) gives polylogarithmic updates on one machine. The main obstacle on two machines is that an erasure can change many distinct second finishes even when all first finishes agree.

We represent two greedy trajectories by scalar maps whose integer turns record the count. A vertex requests one extra input when a truncated map loses information. Older versions need only give controlled bounds. When combining them, we charge changes of the maximum so that each incoming change pays for at most one outgoing change, apart from separately bounded corrections.

For listing, a balanced 2–3 tree groups candidates in finish order. Each branch stores the largest start among its candidates. This lets the traversal skip a subtree as soon as it knows that every job in it is unavailable.

## Verify

From this directory, with Lean 4.37.0, Python 3.10 or later and GNU coreutils, run

```sh
sha256sum --quiet -c SHA256SUMS
python3 -B verification/replay.py
python3 -B verification/check.py
```

The [guide](lean/README.md) covers the clean build, kernel checks, Comparator, additional tests and CPU requirements. The [Python example](verification/README.md) is separate from the verified programs.

## Build and license

Run `bash paper/build.sh` with pdfLaTeX, Latin Modern, AMS, mathtools, geometry, array, booktabs, microtype and hyperref. The bibliography is in the source. The repository's Apache-2.0 license applies.
