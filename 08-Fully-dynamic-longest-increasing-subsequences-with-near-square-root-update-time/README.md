# Fully dynamic longest increasing subsequences with near-square-root update time

[![Hexagon: 2612.05433v1](https://img.shields.io/badge/Hexagon-2612.05433v1-4F46A5)](https://hexagonmath.org/2612.05433v1)

**Each insertion, deletion or substitution returns the exact length of a longest strictly increasing subsequence in $O(\sqrt{n}\log^2 n)$ deterministic worst-case time** for capacity $n\ge 2$. The uniform bound $O(\sqrt{n+1}\log^2(n+2))$ also covers capacities zero and one.

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Lean statement and proof](lean/DynamicLIS/RamMain.lean#L110) · [Verification guide](lean/README.md#verify)

## Problem and result

Fix a capacity $n$ and start from any sequence of at most $n$ comparable keys. Insert at any gap, delete at any occupied rank or replace the key there, always respecting capacity. A subsequence must increase strictly. Equal keys cannot extend it, and the empty sequence has length zero.

One comparison RAM program works for every capacity and ordered key type. Initialization takes $O((n+1)\log^2(n+2))$ steps. The same bound in words covers peak storage, including old versions during rebuilding. The current length is readable in $O(1)$ time. The bounds use the **supplied capacity**, even after many deletions. Later edits may depend on the observed storage and running times.

## How the bounds evolved

The table compares worst-case update times for the global, unweighted problem. For this comparison $n\ge 2$ and $r$ denotes the LIS length.

| Work | Worst-case update |
| --- | --- |
| [Chen, Chu and Pinsker (2013)](https://arxiv.org/abs/1309.7724v4) | $O(r\log(2+n/r))$<br>For $r\ge 1$ |
| [Kociumaka and Seddighin (2021)](https://arxiv.org/pdf/2011.10874v2#page=20) | $O(n^{2/3}\log^4 n)$<br>Randomized |
| **This work** | $O(\sqrt{n}\log^2 n)$<br>Deterministic |

Chen, Chu and Pinsker describe insertion and an extension to deletion, with a separate query for a subsequence. Kociumaka and Seddighin give a bound independent of $r$, with success probability at least $1-n^{-10}$ per step in their setting. The table includes their cost for sequence access under rank edits.

[Static weighted ranges](https://arxiv.org/abs/2610.20983) and [batches of independent edit queries](https://arxiv.org/abs/2611.40031) have different guarantees. Here each change persists into the next operation. The answer is a length for the whole sequence. Returning a witness is outside the theorem.

## Proof idea

Store the pile tops from patience sorting at block boundaries. Adding one incoming top can add at most one outgoing top, and its key may change. Scanning $(4,2,5)$ from $\lbrace 1,6\rbrace$ gives $\lbrace 1,2,5\rbrace$. Starting with an extra $3$ gives an extra $4$ at the end.

A block stores profiles that count tops at or below each threshold. Subtracting a common offset within each group of profiles limits a repair to one path in a tree. Searching for the first disagreement of two ranks then finds the changed top. A rank edit reduces to rebuilding a block and propagating a constant number of these changes. A second partition grows by one block per edit, keeping both block sizes and rebuilding costs bounded in the worst case.

## Lean verification

[Theorem 1.1](paper/main.pdf#page=1) is proved as `DynamicLIS.Square.RAM.exact_dynamic_lis`. Lean checks the numeric instruction program, cold initialization, exact answers, worst-case transition counts and peak RAM words. The constants are large. The optional native tests use smaller arrays and an [independent quadratic algorithm](verification/oracle.py).

[Challenge](lean/Challenge.lean) states the result using only Std. [Solution](lean/Solution.lean) proves the matching `uniform_dynamic_lis` from the same construction. The [comparison guide](lean/README.md#independent-statement) explains the numeric guards and adaptive quantifiers.

From this directory, with the [pinned Lean toolchain](lean/lean-toolchain), Python 3.10 or later and pdfLaTeX installed, run

```sh
(cd lean && bash verify.sh --fresh)
bash paper/build.sh
```

The [guide](lean/README.md#verify) gives the printed types, axiom audit, checksums and replay commands.
