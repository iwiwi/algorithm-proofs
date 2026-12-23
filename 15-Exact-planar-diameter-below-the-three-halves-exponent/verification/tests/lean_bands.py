"""Check the banded input promise and compare the compiled program with Floyd-Warshall."""

from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import gcd
from random import Random
from subprocess import run

from lean_machine import inputs, orbits, rotation, signed_distances


def on_bands(x, scales):
    for p, r, b in scales:
        # Choose the nearest multiple with ties going to the larger one.
        k = (2*x+p)//(2*p)
        residual = x-k*p
        if abs(residual) > b:
            return None
        x = k*r+residual
    return x


def narrow(x, scales):
    for p, r, b in scales:
        k, e = divmod(x+b, p)
        x = r*k + min(e, r-1) - b
    return x


def arithmetic():
    for p in range(1, 17):
        for b in range((p-1)//3+1):
            for r in range(3*b+1, p+1):
                ss = [(p, r, b)]
                data = [(x, narrow(x, ss)) for x in range(-3*p, 3*p+1)]
                for (x, a), (y, c) in zip(data, data[1:]):
                    assert 0 <= c-a <= y-x
                ok = [(x, a) for x, a in data if on_bands(x, ss) is not None]
                for x, a in ok:
                    assert abs(a) <= abs(x)
                    assert on_bands(x, ss) == a
                    assert x == a+(p-r)*((a+b)//r)
                for (x, a), (y, c), (z, d) in product(ok, repeat=3):
                    assert (x <= y+z) == (a <= c+d)
                    assert (x == y+z) == (a == c+d)
    # At b=2, r=5, two allowed terms summing to 3 beat a direct cost of 2.
    invalid = [(7, 5, 2)]
    assert 2 < 5-2 and narrow(2, invalid) > narrow(5, invalid)+narrow(-2, invalid)


def satisfies(dist, heads, rev):
    n = len(dist)
    divisor = max(1, gcd(*(dist[i][j]+dist[j][k]-dist[i][k]
                          for i in range(n) for j in range(n) for k in range(n))))
    trips = sum(dist[heads[rev[d]]][x]+dist[x][heads[rev[d]]] for d, x in enumerate(heads))
    return trips <= 12*n*divisor


def check(n, heads, rev, rot, w, ss, kind, counter):
    h = len(heads)
    missing = n**3+1
    assert len(ss) <= n.bit_length()
    assert all(0 <= b and 3*b < r <= p <= n**3 for p, r, b in ss)
    assert all(abs(a) <= n*n or a == missing for a in w)
    faces = list(orbits([rot[j] for j in rev])) if h else [[]]
    face = [None]*h
    for i, region in enumerate(faces):
        for d in region:
            face[d] = i
    assert 2*(n+len(faces)) == h+4
    dist = signed_distances(n, heads, rev, w)
    if any(dist[i][i] < 0 for i in range(n)):
        return
    if any(None in row for row in dist):
        expected = (-1, [])
        counter['unreachable'] += 1
    else:
        new = [[on_bands(x, ss) for x in row] for row in dist]
        if any(None in row for row in new):
            return
        if not satisfies(new, heads, rev):
            return
        # Independently check the transformed shortest walks on the raw darts.
        costs = [narrow(a, ss) if a != missing else a for a in w]
        assert new == signed_distances(n, heads, rev, costs)
        if any(on_bands(a, ss) is None for a in w if a != missing):
            counter['off-band darts'] += 1
        if not satisfies(dist, heads, rev):
            counter['beyond unscaled promise'] += 1
        if min(w, default=0) < 0:
            counter['negative'] += 1
        if any(costs[i] != a for i, a in enumerate(w)):
            counter['changed'] += 1
        if len(ss) >= 2 and all(any(narrow(x, ss[:j]) != narrow(x, ss[:j+1])
                                   for row in dist for x in row) for j in range(len(ss))):
            counter['successive changes'] += 1
        counter['finite'] += 1
        ecc = list(map(max, dist))
        expected = max(ecc), ecc
    counter[kind] += 1
    yield ([3, n, h, len(faces), 1, *heads, *rev, *rot, *face, *w, len(ss),
            *(z for t in ss for z in t)], expected)


def families(rng, cases, counter):
    a, b, c = rotation(2, [[1], [0]])
    for w in product((*range(-4, 5), 9), repeat=2):
        for scales in ([], [(8, 4, 1)], [(4, 1, 0)], [(3, 2, 0), (2, 1, 0)]):
            yield from check(2, a, b, c, w, scales, 'two', counter)
    for n in (5, 7, 9, 11, 13, 17, 20):
        a, b, c = rotation(n, [list(range(1, n))]+[[0] for _ in range(n-1)])
        p, q = n*n//2, n+1
        w = [p+(i%2) for i in range(1, n)]+[0]*(n-1)
        yield from check(n, a, b, c, w, [(p, 4, 1)], 'spokes', counter)
        if p > 4*q:
            w = [p+q+1, q, 1]+[0]*(2*n-5)
            yield from check(n, a, b, c, w, [(p, 4*q, q+1), (q, 4, 1)], 'nested', counter)
    for n, a, b, c in inputs(rng, cases):
        h = len(a)
        if not h:
            yield from check(n, a, b, c, [], [(1, 1, 0)], 'single', counter)
            continue
        p = max(2, n*n//3)
        prices = [p*rng.randrange(-1, 2) for _ in range(n)]
        delta = [prices[a[b[d]]]-prices[y] for d, y in enumerate(a)]
        # Open a spanning tree. Extra arcs can be absent or deliberately too long.
        tree = [False]*h
        seen = {0}
        while len(seen) < n:
            i = rng.choice([i for i, x in enumerate(a) if x not in seen and a[b[i]] in seen])
            tree[i] = tree[b[i]] = True
            seen.add(a[i])
        w = [d if e else rng.choice((n**3+1, n*n-1)) for d, e in zip(delta, tree, strict=True)]
        yield from check(n, a, b, c, w, [(p, 1, 0)], 'plateau', counter)
        yield from check(n, a, b, c, [n**3+1 if a[i] == 0 else x for i, x in enumerate(w)],
                         [(n**3, 1, 0)], 'cut', counter)
        if p > 7:
            marks = rng.sample([i for i, t in enumerate(tree) if t], 2)
            signed = list(w)
            for i in marks:
                signed[i] += 1
            yield from check(n, a, b, c, signed, [(p, 7, 2)], 'prices', counter)
            edge = marks[0]
            if w[edge] <= p:
                signed[edge] += p
                yield from check(n, a, b, c, signed, [(p, 7, 2)], 'heavy', counter)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--cases', type=int, default=35)
    parser.add_argument('--seed', type=int, default=158471)
    parser.add_argument('--executable', required=True)
    args = parser.parse_args()
    arithmetic()
    counts = Counter()
    tests = list(families(Random(args.seed), args.cases, counts))
    message = ''.join(' '.join(map(str, x))+'\n' for x, _ in tests)
    lines = run([args.executable], input=message, check=True, stdout=-1, text=True).stdout.splitlines()
    for (case, expected), answer in zip(tests, lines, strict=True):
        value, time, *eccentricities = map(int, answer.split())
        assert (value, eccentricities) == expected, (case, answer, expected)
        assert time > 0
        counts['instructions'] += time
    assert counts['beyond unscaled promise'] and counts['successive changes']
    print('Scale checks passed', args.seed, len(tests), dict(counts))


if __name__ == '__main__':
    main()
