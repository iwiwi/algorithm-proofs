"""Feed materialized inputs to the evaluator of the proved machine program."""

from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import gcd
from random import Random
from subprocess import run

from lean_pad import orbits
from planar import bfs, cycle, floyd, instance


def rotation(n, neighbors):
    darts = [(v, u) for v in range(n) for u in neighbors[v]]
    idx = {e: i for i, e in enumerate(darts)}
    rot = [None] * len(darts)
    for v in range(n):
        for x, y in cycle(neighbors[v]):
            rot[idx[v, x]] = idx[v, y]
    return [v for v, _ in darts], [idx[y, x] for x, y in darts], rot


def inputs(rng, m):
    yield 1, [], [], []
    for n in range(2, 7):
        yield n, *rotation(n, [[u for u in (i - 1, i + 1) if 0 <= u < n] for i in range(n)])
        if n > 2:
            yield n, *rotation(n, [[(i - 1) % n, (i + 1) % n] for i in range(n)])
            yield n, *rotation(n, [list(range(1, n))] + [[0] for _ in range(1, n)])
    for t in range(m):
        if t % 3 == 0:
            n = rng.randrange(3, 10)
            neighbors = [[] for _ in range(n)]
            for x in range(1, n):
                y = rng.randrange(x)
                neighbors[y].append(x)
                neighbors[x].append(y)
            for row in neighbors:
                rng.shuffle(row)
            yield n, *rotation(n, neighbors)
        else:
            _, _, _, a, b, *_ = instance(
                rng, rng.randrange(3, 6), rng.randrange(1, 4), rng.randrange(1, 3), 'unit')
            around = {d[::-1]: e for f in a + b for d, e in cycle(list(cycle(f)))}
            darts = list(around)
            rng.shuffle(darts)
            idx = {d: i for i, d in enumerate(darts)}
            n = 1 + max(x for x, _ in darts)
            yield n, [x for x, _ in darts], [idx[d[::-1]] for d in darts], [
                idx[around[d]] for d in darts]


def checks(rng, m):
    for t, (n, heads, rev, rot) in enumerate(inputs(rng, m)):
        h = len(heads)
        faces = list(orbits([rot[rd] for rd in rev])) if h else [[]]
        rng.shuffle(faces)
        face = [None] * h
        for j, group in enumerate(faces):
            for d in group:
                face[d] = j
        assert len({(heads[rev[d]], heads[d]) for d in range(h)}) == h
        assert 2 * (n + len(faces)) == h + 4
        assert sorted(rot) == list(range(h))
        assert all(rev[rev[d]] == d and heads[rot[d]] == heads[d] for d in range(h))
        assert len(list(orbits(rot))) == (n if h else 0)
        if h <= 4:
            tests = list(product(range(2), repeat=h))
        else:
            tests = [[rng.randrange(2) for _ in range(h)]]
            if t < 14 or t % 6 == 0:
                tests += [[1] * h, [0] * h, [int(heads[rev[i]] < heads[i]) for i in range(h)]]
        for w in tests:
            g = {i: {} for i in range(n)}
            for d, x in enumerate(heads):
                g[heads[rev[d]]][x] = w[d]
            kind = 'unit' if all(w) else 'binary'
            distances = bfs(g) if all(w) else floyd(g)
            diameter = max(max(row.values()) for row in distances.values())
            assert 0 <= diameter < n
            yield ([0, n, h, len(faces), max(w, default=0), *heads, *rev, *rot, *face, *w],
                   kind, (diameter, [max(distances[x].values()) for x in range(n)]))


def signed_distances(n, heads, rev, w):
    """Exact Floyd-Warshall. Skip absent summands before addition."""
    d = [[0 if x == y else None for y in range(n)] for x in range(n)]
    for i, y in enumerate(heads):
        if w[i] != n**3 + 1:
            d[heads[rev[i]]][y] = w[i]
    for k in range(n):
        for x in range(n):
            if d[x][k] is None:
                continue
            for y in range(n):
                if d[k][y] is None:
                    continue
                a = d[x][k] + d[k][y]
                if d[x][y] is None or d[x][y] > a:
                    d[x][y] = a
    return d


def directed_weights(n, heads, rev, rng, full):
    h = len(heads)
    absent = n**3 + 1
    if not h:
        yield []
        return
    if h <= 4 and full:
        yield from product((-1, 0, 1, 2, absent), repeat=h)
        return
    potential = [rng.randrange(n * n - 1) for _ in range(n)]
    delta = [potential[heads[rev[i]]] - potential[heads[i]] for i in range(h)]
    # Every two opposite reduced arc costs add up to at most two.
    reduced = [rng.randrange(2) for _ in range(h)]
    for i, j in enumerate(rev):
        if reduced[j] == 0 and rng.randrange(3) == 0:
            reduced[i] = 2
    yield [a + b for a, b in zip(delta, reduced, strict=True)]
    if n >= 6 and h == 2*(n-1):
        # Spend the whole sum allowance on two edges of a tree. The unit
        # edge fixes the period. A further unit on the other edge would fail.
        z = [0] * h
        z[0] = 6*n-1
        z[next(i for i in range(h) if i not in (0, rev[0]))] = 1
        yield z
    if full:
        stride = max(1, n*n//4)
        price = [rng.randrange(stride) for _ in range(n)]
        yield [price[heads[rev[i]]] - price[y] + stride*rng.randrange(2)
               for i, y in enumerate(heads)]
        if n >= 3 and h == 2*n and all(heads.count(i) == 2 for i in range(n)):
            yield [1 if (heads[rev[i]]+1) % n == y else absent for i, y in enumerate(heads)]
        yield delta
        yield [absent] * h
        yield [absent if heads[i] < heads[rev[i]] else -n * n for i in range(h)]
        yield [n * n if heads[i] < heads[rev[i]] else -n * n for i in range(h)]
    # A sparse subset can be expensive or missing. The checker independently
    # verifies the promise, including reachability of every ordered pair.
    for severe in (False, True):
        w = list(delta)
        for i in range(h):
            if rng.randrange(3) == 0:
                w[i] = absent if severe or rng.randrange(2) == 0 else n * n
        yield w
    # Retain a connected zero-cost spanning tree and change every other edge.
    active = [False] * h
    seen = {0}
    while len(seen) < n:
        i = rng.choice([i for i, x in enumerate(heads) if x not in seen and heads[rev[i]] in seen])
        seen.add(heads[i])
        active[i] = active[rev[i]] = True
    yield [c if active[i] else rng.choice((absent, n*n)) for i, c in enumerate(delta)]


def directed_checks(rng, cases):
    for t, (n, heads, rev, rot) in enumerate(inputs(rng, cases)):
        h = len(heads)
        faces = list(orbits([rot[rd] for rd in rev])) if h else [[]]
        rng.shuffle(faces)
        face = [None] * h
        for j, group in enumerate(faces):
            for d in group:
                face[d] = j
        assert 2 * (n + len(faces)) == h + 4
        assert all(rev[rev[d]] == d and heads[rot[d]] == heads[d] for d in range(h))
        for w in directed_weights(n, heads, rev, rng, t <= 14 or t % 7 == 0):
            assert all(a == n**3 + 1 or abs(a) <= n*n for a in w)
            distances = signed_distances(n, heads, rev, w)
            if any(distances[v][v] < 0 for v in range(n)):
                continue
            weak = n**3 + 1 in w
            if any(None in row for row in distances):
                kind, W, expected = 'infinite', 0, (-1, [])
            else:
                trips = [distances[heads[rev[i]]][y] + distances[y][heads[rev[i]]]
                         for i, y in enumerate(heads)]
                bound = max(trips, default=0)
                stride = max(1, gcd(*(distances[i][j]+distances[j][k]-distances[i][k]
                                      for i in range(n) for j in range(n) for k in range(n))))
                if sum(trips) > 12*n*stride:
                    continue
                W = int(bound > 0)
                ecc = [max(row) for row in distances]
                expected = (max(ecc), ecc)
                kind = ('average' if bound > 2*stride else 'periodic' if bound > 2
                        else 'missing' if weak else 'signed')
            yield [2, n, h, len(faces), W, *heads, *rev, *rot, *face, *w], kind, expected


def components(rng, m):
    # Enumeration includes loops and isolated vertices. The random part
    # contains parallel arcs, chains, sinks and interleaved components.
    yield 0, []
    for n in range(1, 4):
        for mask in range(1 << (n * n)):
            yield n, [(i, j) for i in range(n) for j in range(n) if mask >> (i * n + j) & 1]
    for t in range(m):
        n = rng.randrange(4, 30)
        es = [(rng.randrange(n), rng.randrange(n)) for _ in range(rng.randrange(3 * n))]
        if t % 3 == 0:
            es.extend((i, i + 1) for i in range(n - 1))
        if t % 3 == 1:
            es = [(min(x, y), max(x, y)) for x, y in es] * 2
        if t % 3 == 2:
            es.extend((i, (i + 2) % n) for i in range(n))
        rng.shuffle(es)
        yield n, es


def group_checks(rng, m):
    for n, edges in components(rng, m):
        msg = [1, n, len(edges)]
        for x, y in edges:
            msg.extend([x, y])
        yield msg, 'components', (n, edges)


def validate(n, edges, out):
    t, k, *labels = out
    assert len(labels) == n and set(labels) == set(range(k))
    reach = [[i == j for i in range(n)] for j in range(n)]
    for x, y in edges:
        assert labels[x] <= labels[y]
        reach[x][y] = True
    for v in range(n):
        for x in range(n):
            if reach[x][v]:
                for y in range(n):
                    reach[x][y] |= reach[v][y]
    for x in range(n):
        for y in range(n):
            assert (labels[x] == labels[y]) == (reach[x][y] and reach[y][x])
    return t


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--seed', type=int, default=153148)
    cli.add_argument('--cases', type=int, default=45)
    cli.add_argument('--executable', required=True)
    args = cli.parse_args()
    rng = Random(args.seed)
    tests = list(checks(rng, args.cases)) + list(group_checks(rng, args.cases))
    tests.extend(directed_checks(rng, args.cases))
    message = ''.join(' '.join(map(str, case)) + '\n' for case, _, _ in tests)
    lines = run([args.executable], input=message, check=True, stdout=-1, text=True).stdout.splitlines()
    stats = Counter()
    for (case, kind, expected), answer in zip(tests, lines, strict=True):
        out = list(map(int, answer.split()))
        if kind == 'components':
            t = validate(*expected, out)
        else:
            got, t, *rows = out
            assert (got, rows) == expected, (case, got, rows, expected)
        assert t > 0
        stats[kind] += 1
        stats['instructions'] += t
    print('Machine checks passed', args.seed, dict(stats))


if __name__ == '__main__':
    main()
