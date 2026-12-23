"""Check both phase programs and the two expanded metrics against integer Floyd-Warshall."""

from argparse import ArgumentParser
from collections import Counter
from math import gcd
from random import Random
from subprocess import run

from lean_machine import inputs, rotation, signed_distances
from lean_period import face_labels


def cases(rng, count):
    yield 1, [], [], [], [], 0, 1, 0
    # A one-way cycle with a one-edge shortcut. The old metric can have
    # consecutive distances even when the two new metrics are very short.
    for n in [4, 5, 6, 7, 9, 11, 17, 26, 37]:
        around = [[(i-1) % n, (i+1) % n] for i in range(n)]
        around[0].append(2)
        around[2].append(0)
        a, b, c = rotation(n, around)
        for step in [1, n-2]:
            delta = [0]*n if step == 1 else [rng.randint(-n, n) for _ in range(n)]
            w = []
            for i, y in enumerate(a):
                x = a[b[i]]
                if (x+1) % n == y:
                    w.append(step+delta[x]-delta[y])
                elif x == 0 and y == 2:
                    w.append(2*step-1+delta[x]-delta[y])
                else:
                    w.append(n**3+1)
            for o in sorted({0, 1, 2, n-1, rng.randrange(n)}):
                yield n, a, b, c, w, o, step*n, 1

    # Every coarse maximizer can lose. A negative price also exercises
    # the wraparound colors. No approximation is used to compare answers.
    for n in range(5, 16):
        a, b, c = rotation(n, [list(range(1, n))]+[[0] for _ in range(n-1)])
        for band in range(1, 4):
            for period in [3*band+1, n**2//2]:
                for shift in [0, -1]:
                    price = [0, shift]+[shift+1]*(n-2)
                    w = [price[a[b[d]]] if y == 0 else
                         period+(-band if y == 1 else band)-price[y] for d, y in enumerate(a)]
                    if (n-1)*(4*band+1) <= 12*n:
                        yield n, a, b, c, w, 0, period, band

    for t, (n, a, b, c) in enumerate(inputs(rng, count)):
        if not a:
            continue
        h = len(a)
        root = rng.randrange(n)
        # Include unreachable cases with some directions missing.
        if t % 5 == 0:
            yield n, a, b, c, [n**3+1 if y == root else 0 for y in a], root, n**3, 0
        period = max(1, n*n//3)
        band = min((period-1)//3, rng.randrange(3))
        bound = (n*n-period-band)//2
        potential = [rng.randint(-bound, bound) for _ in range(n)]
        # Choose a spanning in-tree of reduced cost zero. Add reverse
        # arcs at multiples of the given period, with at most two
        # perturbations. A simple path accumulates at most 'band' error.
        tree, seen = [], {root}
        while len(seen) < n:
            i = rng.choice([i for i, x in enumerate(a) if x in seen and a[b[i]] not in seen])
            tree.append(i)
            seen.add(a[b[i]])
        q = [n**3+1]*h
        for i in tree:
            q[i] = 0
            q[b[i]] = period if t % 6 else 0
        if t % 6:
            for i in rng.sample(tree, min(band, len(tree))):
                q[b[i]] += rng.choice([-1, 1])
        w = [potential[a[b[i]]]-potential[y]+q[i] if q[i] <= n*n
             else (n**3+1 if t % 6 else rng.choice([n*n, n**3+1])) for i, y in enumerate(a)]
        yield n, a, b, c, w, root, period, band


def verify(case, counts):
    n, a, b, c, w, o, P, B = case
    h = len(a)
    f = 2+h//2-n
    faces = face_labels(b, c)
    assert f == max(faces, default=0)+1
    assert 0 <= 3*B < P <= n**3
    assert all(abs(v) <= n*n or v == n**3+1 for v in w)
    d = signed_distances(n, a, b, w)
    assert all(d[i][i] == 0 for i in range(n))
    base = [4, n, h, f, 1, *a, *b, *c, *faces, *w, o, P, B]
    if any(None in row for row in d):
        counts['unreachable'] += 1
        return (base, (-1, [])), None
    price = [r[o] for r in d]
    Q = [[d[x][y]+price[y]-price[x] for y in range(n)] for x in range(n)]
    assert all(min(row) == 0 for row in Q)
    C = [[((v+B)//P)*P for v in row] for row in Q]
    R = 3*B+1
    L = []
    for x in range(n):
        assert all(abs(v-s) <= B for v, s in zip(Q[x], C[x], strict=True))
        L.append([v-(s//P)*(P-R) for v, s in zip(Q[x], C[x], strict=True)])
    ends = [(a[b[i]], y) for i, y in enumerate(a)]

    def measure(table):
        arcs = [table[x][y] for x, y in ends]
        divisor = max(1, gcd(*arcs))
        assert min(arcs, default=0) >= 0
        return divisor, sum(arcs)//divisor

    u, m = measure(C)
    v, k = measure(L)
    if max(m, k) > 12*n:
        counts['outside phase promise'] += 1
        return None, None
    for matrix in [C, L]:
        darts = [matrix[x][y] for x, y in ends]
        # These artificial dart lengths never use the missing-arc tag
        # on the generated instances.
        assert n**3+1 not in darts
        assert matrix == signed_distances(n, a, b, darts)
    counts['two different units'] += u != v
    counts['beyond unscaled promise'] += measure(Q)[1] > 6*n
    counts['all zero'] += m == k == 0
    counts['signed'] += min(w, default=0) < 0
    counts['endpoint pairs'] += 2*n*n
    counts['finite'] += 1
    ecc = [max(row) for row in d]
    H = [max(c-p for c, p in zip(row, price, strict=True)) for row in C]
    colors = [p % P // (B+1) for p in price]
    boost = [-R*(p//P)-(p % P) % (B+1) for p in price]
    rows = [[] for _ in range(5)]
    for x in range(n):
        home = ((-H[x]) % P)//(B+1)
        counts['wrapped'] += ((-H[x]) % P)+2*B >= P
        counts['coarse winner loses'] += all(
            C[x][i]-price[i] < H[x] for i in range(n) if d[x][i] == ecc[x])
        counts['ties'] += d[x].count(ecc[x]) > 1
        target = [home, home+1, home+2, 0, 1]
        for j, color in enumerate(target):
            counts['empty colors'] += color not in colors
            rows[j].append(max(L[x][i]+boost[i]-(colors[i] != color)*(10*n**3+1)
                               for i in range(n)))
        assert all(colors[i] in target for i in range(n) if d[x][i] == ecc[x])
    data = [max(ecc), u, m, v, k, *ecc, *price, *H, *sum(rows, [])]
    return (base, (max(ecc), ecc)), ([n, h, 1, o, *a, *b, *c, *w, P, B], data)


def exercise(executable, tests, stats, machine):
    message = ''.join(' '.join(map(str, x))+'\n' for x, _ in tests)
    lines = run([executable], input=message, check=True, stdout=-1, text=True).stdout.splitlines()
    for (case, expected), answer in zip(tests, lines, strict=True):
        actual = list(map(int, answer.split()))
        if machine:
            value, time, *eccentricities = actual
            assert time > 0
            stats['instructions'] += time
            actual = value, eccentricities
        assert actual == expected, (case, actual, expected)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--cases', type=int, default=45)
    parser.add_argument('--seed', type=int, default=159743)
    parser.add_argument('--machine', required=True)
    parser.add_argument('--executable', required=True)
    args = parser.parse_args()
    stats = Counter()
    primary, reduced = [], []
    for case in cases(Random(args.seed), args.cases):
        a, b = verify(case, stats)
        if a:
            primary.append(a)
        if b:
            reduced.append(b)
    for event in ['beyond unscaled promise', 'coarse winner loses', 'empty colors', 'wrapped',
                  'all zero', 'two different units', 'signed', 'ties']:
        assert stats[event], event
    exercise(args.executable, reduced, stats, False)
    exercise(args.machine, primary, stats, True)
    print('Phase checks passed', args.seed, len(primary), len(reduced), dict(stats))


if __name__ == '__main__':
    main()
