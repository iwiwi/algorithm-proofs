"""Check the Lean signed and subdivision reductions against independent Floyd distances."""

from argparse import ArgumentParser
from collections import Counter
from math import gcd
from random import Random
from subprocess import run

from lean_pad import orbits
from lean_machine import inputs, rotation, signed_distances


def instances(rng, m):
    for n in range(6, 17):
        heads, rev, rot = rotation(n, [[y for y in (x-1, x+1) if 0 <= y < n]
                                        for x in range(n)])
        # The total promise is tight and one direction is unusually expensive.
        w = [0] * len(heads)
        w[0] = 6*n-1
        w[-1] = 1
        yield n, heads, rev, rot, w, 1, rng.randrange(n)
        # Split both sides with unequal lengths and unequal center residues.
        w = [4+i % 7 for i in range(len(heads))]
        yield n, heads, rev, rot, w, 3, rng.randrange(n)
    for n in range(3, 30):
        heads, rev, rot = rotation(n, [[(i - 1) % n, (i + 1) % n] for i in range(n)])
        forward = [y == (heads[rev[i]] + 1) % n for i, y in enumerate(heads)]
        for price in ([0] * n, [rng.randrange(-n, n+1) for _ in range(n)]):
            for missing in (True, False):
                # A long directed cycle. Expensive reverse arcs may break the
                # congruence, although all shortest distances satisfy it.
                w = [price[heads[rev[i]]] - price[y] + 1 if forward[i]
                     else (n**3+1 if missing else n*n) for i, y in enumerate(heads)]
                yield n, heads, rev, rot, w, 1, rng.randrange(n)
    for t, (n, heads, rev, rot) in enumerate(inputs(rng, m)):
        if not heads:
            continue
        bound = 0 if t % 9 == 0 else (2 if t % 3 else 2*rng.randrange(2, 8))
        stride = rng.randrange(1, 1 + max(1, n*n//max(bound+2, 1)))
        pivot = (n*n-stride*(bound//2))//2
        if pivot < 0:
            continue
        price = [rng.randrange(-pivot, pivot+1) for _ in range(n)]
        w = [price[heads[rev[i]]] - price[y] + stride*rng.randrange(bound//2+1)
             for i, y in enumerate(heads)]
        yield n, heads, rev, rot, w, bound//2, rng.randrange(n)
        if t % 4 == 0:
            # Plant an arbitrary redundant edge if it preserves all distances.
            d = signed_distances(n, heads, rev, w)
            for i in rng.sample(range(len(heads)), len(heads)):
                old = w[i]
                w[i] = n**3 + 1 if i % 2 else n*n
                if signed_distances(n, heads, rev, w) != d:
                    w[i] = old
            yield n, heads, rev, rot, w, bound//2, rng.randrange(n)


def face_labels(rev, rot):
    labels = [None]*len(rot)
    for i, cycle in enumerate(orbits([rot[j] for j in rev])):
        for x in cycle:
            labels[x] = i
    return labels


def check(case, answer, stats):
    n, heads, rev, rot, w, W, root = case
    h = len(heads)
    assert all(a == n**3+1 or abs(a) <= n*n for a in w)
    d = signed_distances(n, heads, rev, w)
    assert all(d[i][i] == 0 and None not in d[i] for i in range(n))
    s = max(1, gcd(*(d[i][j]+d[j][k]-d[i][k]
                     for i in range(n) for j in range(n) for k in range(n))))
    ends = [(heads[rev[i]], y) for i, y in enumerate(heads)]
    trips = [d[x][y]+d[y][x] for x, y in ends]
    assert min(trips) >= 0 and sum(trips) <= 12*n*s*W
    stats['tight'] += 0 < sum(trips) == 12*n*s*W
    stats['average'] += max(trips) > 2*s*W
    stats['periodic'] += s > 1
    stats['zero'] += max(trips) == 0
    stats['missing'] += n**3+1 in w
    stats['redundant'] += any(a != n**3+1 and (a-d[x][y]) % s
                              for a, (x, y) in zip(w, ends, strict=True))
    p = [x[root] for x in d]
    q = [d[x][y]+p[y]-p[x] for x, y in ends]
    assert min(q) >= 0 and s == max(1, gcd(*q))
    c = [x//s for x in q]
    z = sum(x//max(1, W) for x in c)
    assert z <= 12*n
    stats['new_vertices'] += z
    stats['two_sided'] += any(c[i] >= W > 0 and c[j] >= W for i, j in enumerate(rev))
    e = [max(row) for row in d]
    data = iter(map(int, answer.split()))
    assert [next(data) for _ in range(3+2*n+h)] == [max(e), s, z, *e, *p, *q]
    N, H = n+z, h+2*z
    home = [next(data) for _ in range(N)]
    assert home == list(range(n)) + [y for i, y in enumerate(heads)
                                     for _ in range(c[i]//max(1, W))]
    b, r, t, f, a = zip(*[tuple(next(data) for _ in range(5)) for _ in range(H)])
    assert min(a) >= 0 and max(a) <= max(1, W)
    assert all(r[r[i]] == i and b[i] != b[r[i]] and b[t[i]] == b[i] for i in range(H))
    assert list(b[:h]) == heads and list(t[:h]) == rot
    assert sorted(t) == list(range(H)) and len(list(orbits(t))) == N
    assert list(f[:h]) == face_labels(rev, rot)
    walks = list(orbits([t[j] for j in r]))
    assert all(len({f[i] for i in cycle}) == 1 for cycle in walks)
    assert len(set(f)) == len(walks) and 2*(N+len(walks)) == H+4
    # The enlarged directed graph has no parallel edges. Recompute the entire
    # metric, checking the lift back to all original distances and the fact that
    # each new target is dominated by its home vertex.
    assert len({(b[i], b[r[i]]) for i in range(H)}) == H
    dd = signed_distances(N, b, r, a)
    for x in range(n):
        row = [next(data) for _ in range(N)]
        assert row == dd[x]
        restored = [s*row[i]+p[x]-p[y] for i, y in enumerate(home)]
        assert restored[:n] == d[x] and max(restored) == e[x]
        assert all(row[i] <= row[y] for i, y in enumerate(home))
        stats['distances'] += N
    assert next(data, None) is None


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--seed', type=int, default=824446)
    cli.add_argument('--cases', type=int, default=80)
    cli.add_argument('--executable', required=True)
    args = cli.parse_args()
    tests = list(instances(Random(args.seed), args.cases))
    raw = ''.join(' '.join(map(str, [n, len(h), W, root, *h, *r, *rot, *w, *face_labels(r, rot)]))+'\n'
                  for n, h, r, rot, w, W, root in tests)
    lines = run([args.executable], text=True, input=raw, stdout=-1, check=True).stdout.splitlines()
    stats = Counter()
    for case, answer in zip(tests, lines, strict=True):
        check(case, answer, stats)
    assert all(stats[k] for k in ('periodic', 'zero', 'missing', 'redundant', 'average', 'two_sided', 'tight'))
    print('Period and subdivision tests passed', args.seed, len(tests), dict(stats))


if __name__ == '__main__':
    main()
