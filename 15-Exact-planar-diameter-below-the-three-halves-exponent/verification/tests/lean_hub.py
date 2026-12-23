"""Test the hub solver, including signed and one-way updates, against Floyd-Warshall."""

from argparse import ArgumentParser
from collections import Counter
from math import gcd
from random import Random

from lean_machine import inputs, rotation, signed_distances
from lean_period import face_labels
from lean_phase import exercise


def cases(rng, count):
    yield 1, [], [], [], [], [], 0
    # A directed Hamiltonian cycle with a whole fan of additional spokes.
    for n in [3, 4, 5, 6, 7, 9, 13, 15, 17, 21, 27, 32, 36]:
        adj = [list(range(n-1, 0, -1))] + [
            [0]+([i+1] if i < n-1 else [])+([i-1] if i > 1 else [])
            for i in range(1, n)]
        a, b, c = rotation(n, adj)
        for j in range(7):
            step = 1 if j < 4 else max(1, n*n//3)
            price = [0]*n if j < 3 else [rng.randint(-n*n//6, n*n//6) for _ in range(n)]
            cost, actual = [], []
            for i, y in enumerate(a):
                x = a[b[i]]
                bonus = price[x]-price[y]
                cycle = (x+1) % n == y
                edge = step+bonus if cycle else n**3+1
                cost.append(edge)
                if cycle or x != 0 and y != 0 or j % 3 == 2 and x != 0:
                    actual.append(edge)
                else:
                    amt = 1 if j == 0 else 0 if j == 1 else rng.randrange(1+n*n//3)
                    actual.append(amt+bonus)
            yield n, a, b, c, cost, actual, 0
    for i, (n, a, b, c) in enumerate(inputs(rng, count)):
        if not a:
            continue
        o = rng.randrange(n)
        step = [0, 1, n*n//2, n*n][i % 4]
        limit = (n*n-step)//2
        price = [rng.randint(-limit, limit) for _ in range(n)]
        cost, actual = [], []
        for j, y in enumerate(a):
            x = a[b[j]]
            p = price[x]-price[y]
            if i % 11 == 0 and y == o:
                cost.append(n**3+1)
                actual.append(n**3+1)
                continue
            cost.append(step+p)
            cheap = rng.choice([0, step, rng.randrange(step+1)]) if o in (x, y) else step
            actual.append(cheap+p)
        yield n, a, b, c, cost, actual, o


def nested_cases(rng, count):
    a, b, c = rotation(3, [[1, 2], [0], [0]])
    # For source 0 each of two layers alone would give 5. Together they give 0.
    yield (3, a, b, c, [5]*4, [5 if y == 0 else 0 for y in a], 0), [1, 2]
    for n in [2, 3, 4, 5, 7, 9]:
        adj = [[i for i in range(1, n)]]+[[0] for _ in range(1, n)]
        a, b, c = rotation(n, adj)
        w = [1]*len(a)
        yield (n, a, b, c, w, w, 0), []
        if n < 5:
            yield (n, a, b, c, w, [0]*len(a), 0), [0, n-1, 0]
    for _ in range(count):
        n = rng.randrange(3, 10)
        adj = [[(x-1) % n, (x+1) % n] for x in range(n)]
        a, b, c = rotation(n, adj)
        os = rng.sample(range(n), 2)
        p = [rng.randint(-n, n) for _ in range(n)]
        step = max(1, n*n//3)
        w, u = [], []
        for j, y in enumerate(a):
            x = a[b[j]]
            bias = p[x]-p[y]
            old = step+bias if (x+1) % n == y else n**3+1
            w.append(old)
            if x in os or y in os:
                u.append(min(old, rng.randint(0, step)+bias))
            else:
                u.append(old)
        yield (n, a, b, c, w, u, rng.randrange(n)), os


def trip_sum(n, edges, d, o):
    p = [row[o] for row in d]
    q = [d[x][y]+p[y]-p[x] for x, y in edges]
    div = max(1, gcd(*q))
    assert all((d[x][y]+p[y]-p[x]) % div == 0 for x in range(n) for y in range(n))
    assert min(q, default=0) >= 0
    return div, sum(q)//div


def verify(case, stats, os=None):
    n, a, b, c, w, u, o = case
    if os is None:
        os = [o]
    h = len(a)
    f = h//2+2-n
    faces = face_labels(b, c)
    assert max(faces, default=0)+1 == f
    edges = [(a[b[i]], y) for i, y in enumerate(a)]
    assert all(abs(z) <= n*n or z == n**3+1 for z in w+u)
    assert all(w[i] == u[i] or w[i] > u[i] and any(v in e for v in os) for i, e in enumerate(edges))
    d = signed_distances(n, a, b, u)
    z = signed_distances(n, a, b, w)
    assert all(d[x][x] == z[x][x] == 0 for x in range(n))
    test = [5, n, h, f, 1, *a, *b, *c, *faces, *u, len(os), *os, *w]
    if any(None in row for row in d):
        stats['infinite'] += 1
        return (test, (-1, [])), None
    assert all(None not in row for row in z)
    g, m = trip_sum(n, edges, z, o)
    assert m <= 6*n
    stats['outside original trip promise'] += trip_sum(n, edges, d, o)[1] > 6*n
    stats['signed'] += min(u, default=0) < 0
    stats['zero core'] += m == 0
    stats['improvements'] += sum(p > q for p, q in zip(w, u, strict=True))
    stats['finite'] += 1
    ecc = [max(row) for row in d]
    p = [row[o] for row in z]
    hubs = [([row[node] for row in d], d[node]) for node in os]
    stats['layers '+str(len(os))] += 1
    L = n**3
    for x in range(n):
        assert d[x] == [min([z[x][y]]+[u[x]+v[y] for u, v in hubs]) for y in range(n)]
        if len(hubs) != 1:
            # An independent check that these really exercise more than one correction.
            stats['needs both'] += len(hubs) > 1 and all(
                max(min(z[x][y], u[x]+v[y]) for y in range(n)) > ecc[x] for u, v in hubs)
            continue
        inward, outward = hubs[0]
        stats['decrease'] += max(z[x]) > ecc[x]
        stats['multiple targets'] += d[x].count(ecc[x]) > 1
        stats['negative inward'] += inward[x] < 0
        stats['negative outward'] += outward[x] < 0
        # Trace reached nodes independently, including empty halves.
        left, right = 0, 1 << (2*L).bit_length()
        best = -2*L-1
        while right-left > 1:
            mid = (left+right)//2
            eligible = [z[x][y] for y in range(n) if mid <= outward[y]+L < right]
            high = max(eligible, default=-2*L-1)
            cut = inward[x]+mid-L
            stats['empty right'] += not eligible
            stats['exact split'] += high == cut
            if high >= cut:
                left = mid
                stats['go right'] += 1
            else:
                right = mid
                best = max(best, high)
                stats['save right'] += bool(eligible)
        final = max((d[x][y] for y in range(n) if outward[y]+L == left), default=-2*L-1)
        assert max(best, final) == ecc[x]
        stats['saved winner'] += best > final
    return (test, (max(ecc), ecc)), (
        [n, h, 1, o, *a, *b, *c, *w, *u, len(os), *os],
        [max(ecc), g, m, *ecc, *p, *(x for u, v in hubs for t in [u, v] for x in t)])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--machine', required=True)
    parser.add_argument('--executable', required=True)
    parser.add_argument('--cases', type=int, default=50)
    parser.add_argument('--nested', type=int, default=16)
    parser.add_argument('--seed', type=int, default=172057)
    args = parser.parse_args()
    stats = Counter()
    primary, reduced = [], []
    for case in cases(Random(args.seed), args.cases):
        large, small = verify(case, stats)
        primary.append(large)
        if small:
            reduced.append(small)
    # Nontrivial list sizes exceed the theorem's asymptotic size condition on
    # small graphs. Exercise the algorithm independently of the cutoff there.
    for case, os in nested_cases(Random(args.seed+1), args.nested):
        _, small = verify(case, stats, os)
        reduced.append(small)
    for name in ['needs both', 'signed', 'improvements', 'outside original trip promise', 'decrease',
                 'zero core', 'multiple targets', 'empty right', 'exact split', 'go right',
                 'save right', 'negative inward', 'negative outward', 'saved winner', 'infinite']:
        assert stats[name], name
    exercise(args.machine, primary, stats, True)
    exercise(args.executable, reduced, stats, False)
    print('Hub checks passed', args.seed, len(primary), len(reduced), dict(stats))


if __name__ == '__main__':
    main()
