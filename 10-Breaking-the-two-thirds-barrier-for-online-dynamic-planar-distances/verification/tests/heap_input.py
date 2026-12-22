"""Directed planar strip regression fixtures for the Lean extraction loop.

Generate child DDGs by Dijkstra. The independent Floyd--Warshall comparator
uses the original union of directed arcs. A separator is the middle row.
All geometric orderings are explicit. No runtime or theorem inference.
"""
from heapq import heappush, heappop
from random import Random

from .oracle import floyd


def child_distances(n, child):
    graph = [[] for _ in range(5*n)]
    for (u, v), z in child.items():
        graph[u].append((v, z))
    result = []
    for s in range(2*n, 3*n):
        dist = {s: 0}
        q = [(0, s)]
        while q:
            c, u = heappop(q)
            if c != dist[u]:
                continue
            for v, x in graph[u]:
                a = c+x
                if v not in dist or a < dist[v]:
                    dist[v] = a
                    heappush(q, (a, v))
        result.append([dist[t] for t in range(2*n, 3*n)])
    return result


def rectangles(S, costs, reverse):
    if len(S) <= 1:
        return
    a = S[:len(S)//2]
    b = S[len(S)//2:]
    for src, dst in ((a, b), (b, a)):
        if reverse:
            src, dst = src[::-1], dst[::-1]
        for c in costs:
            vals = [c[i][j] for i in src for j in dst]
            for i, h in zip(src, src[1:]):
                for j, k in zip(dst, dst[1:]):
                    assert c[i][k]+c[h][j] <= c[i][j]+c[h][k]
            yield [len(src), len(dst), *src, *dst, *vals]
    yield from rectangles(a, costs, reverse)
    yield from rectangles(b, costs, reverse)


def main():
    rng = Random(9277147)
    for n in (3, 5, 7):
        edges = []
        for v in range(5*n):
            if v % n + 1 < n:
                edges.append((v, v+1))
            if v < 4*n:
                edges.append((v, v+n))
        split = [[], []]
        for u, v in edges:
            split[int(v >= 3*n or (u >= 2*n and rng.randrange(2)))].extend([(u,v), (v,u)])
        # Middle-row arcs alternate ownership. Other horizontal rows and
        # vertical segments through the strip connect each child.
        # The lower fence is made directional in the initial state.
        W = {e: 1 for E in split for e in E if e[0] % n <= n//2 or e[1] % n > n//2}
        fee = 1+5*n*500
        arc = (2*n, 2*n+1)
        for step in range(22):
            if step:
                if step < 8:
                    W[arc] = [1, 0, 49, 0, 49, 0, 1, 500][step]
                elif step < 13:
                    W[(n, n+1)] = (step % 2)*500
                else:
                    W[rng.choice(sorted(W))] = rng.choice([0, 0, 1, 1, 400])
            oracle = floyd(range(5*n), W)
            costs = [child_distances(n, {e: W.get(e, fee) for e in E}) for E in split]
            for rev in (False, True):
                matrices = [[list(row) for row in zip(*c)] for c in costs] if rev else costs
                active = list(range(n))
                tiles = list(rectangles(active, matrices, rev))
                # Include a disconnected vertex outside the finite augmented strip.
                for s in {0, n//2, n-1}:
                    seeds = [int(i == s) for i in active] + [0]
                    expected = []
                    # Get the artificial distances independently when no real path exists.
                    full = {e: W.get(e, fee) for E in split for e in E}
                    all_cost = floyd(range(5*n), full)
                    for i in active:
                        x, y = ((2*n+i, 2*n+s) if rev else (2*n+s, 2*n+i))
                        d = all_cost[x][y]
                        assert (d if d < fee else None) == oracle[x].get(y)
                        expected.append(1+d)
                    expected.append(0)
                    print(n+1, len(tiles), *seeds, *(z for t in tiles for z in t), *expected)
                if n >= 5:
                    # Induced multisource instance on selected rows only.
                    A = sorted(rng.sample(active, n-1))
                    ts = list(rectangles(A, matrices, rev))
                    ds = {i: rng.randrange(5) for i in A if rng.randrange(2)}
                    seeds = [ds[i]+1 if i in ds else 0 for i in active]
                    pair = {(x, y): min(c[x][y] for c in matrices) for x in A for y in A}
                    pair.update({(n, i): x for i, x in ds.items()})
                    ex = floyd([*A, n], pair)[n]
                    print(n, len(ts), *seeds, *(z for t in ts for z in t),
                          *(ex[i]+1 if i in ex else 0 for i in active))


if __name__ == '__main__':
    main()
