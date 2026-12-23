"""Independent small-instance checks for compressed checkpoints.

The three-level schedule below uses integer masks. Most tests choose a
small modulus by exhaustive search, which makes wraps and carries frequent.
A second path uses the per-query prime searches in precision.py with their
reduced candidate pools. Either path explicitly checks every protected cut.
"""

from collections import Counter
from itertools import product
from math import prod
from random import Random

from precision import bits, filtered
from reference import oracle, submasks

GUARDS = (-1, 0, 1)


def cuts(s):
    return ((u, s ^ u) for u in submasks(s))


def direct(f, g):
    return [min((f[u]+g[v], u) for u, v in cuts(s)) for s in range(len(f))]


def solve(f, g, b, stats, search=False):
    n = len(f).bit_length()-1
    k = b+1
    assert len(f) == len(g) == 1 << n
    assert all(abs(v) < 1 << b for v in f+g)
    size = range(1 << n)
    m = 1 << (bits(k)//3+1)
    assert k <= m**3 <= 32*k
    state = [0]*len(f)

    def leading(j):
        return tuple([(v+(1 << b)) >> (k-j) for v in a] for a in (f, g))

    def load(window, j, step):
        i, w, a, b0, c, tags = window
        assert 0 <= i <= j <= j+step <= k
        x, y = leading(j+step)
        h = [v << step for v in state]
        d = j+step-i
        tables = tuple([r-(t << d) for r, t in zip(values, offsets)]
                       for values, offsets in zip((x, y, h), (a, b0, c)))
        u, v, z = tables
        labels = [t << d for t in tags]
        width = w+2+d
        assert len(labels) in (1, 3, 9)
        assert all(abs(t) <= 1 << width for arr in (*tables, labels) for t in arr)
        for s in size:
            for left, right in cuts(s):
                gap = x[left]+y[right]-h[s]
                val = u[left]+v[right]-z[s]
                for delta in ((0, 1) if step else GUARDS):
                    assert (val-delta in labels) == (gap == delta)
                    stats["individual"] += 1
        return u, v, z, labels, width

    def refresh(window, j):
        x, y = leading(j)
        assert state == oracle(x, y)
        u, v, z, labels, width = load(window, j, 0)
        bad = {u[left]+v[right]-z[s]-t-delta for s in size
               for left, right in cuts(s) for t in labels for delta in GUARDS}
        bad.discard(0)
        if search:
            mod = prod(filtered(u, v, [value+t+delta for value in z],
                                width+3, stats, return_mod=True)
                       for t in labels for delta in GUARDS)
        else:
            mod = 1
            while any(t % mod == 0 for t in bad):
                mod += 1
        assert all(t % mod for t in bad)
        a, b0, c = ([r-t % mod for r, t in zip(arr, loaded)]
                    for arr, loaded in zip((x, y, state), (u, v, z)))
        tags = [t % mod + carry*mod for t in labels for carry in GUARDS]
        stats["duplicates"] += len(tags)-len(set(tags))
        stats["refresh"] += 1
        new = (j, bits(mod)+2, a, b0, c, tags)
        load(new, j, 0)
        return new

    def advance(window, j):
        u, v, z, labels, width = load(window, j, 1)
        counts = []
        for delta in (0, 1):
            if search:
                answers = [filtered(u, v, [value+t+delta for value in z],
                                    width+3, stats) for t in labels]
                counts.append([sum(col) for col in zip(*answers)])
            else:
                counts.append([sum(u[left]+v[right] == z[s]+t+delta
                                   for left, right in cuts(s) for t in labels) for s in size])
        state[:] = [2*h+(0 if a else 1 if c else 2)
                    for h, a, c in zip(state, *counts)]
        assert state == oracle(*leading(j+1))
        stats["bits"] += 1

    def block(window, i, depth):
        for t in range(m):
            j = min(k, i + m**(depth-1)*t)
            if depth == 1:
                if j < k:
                    advance(window, j)
                else:
                    stats["skipped"] += 1
            else:
                block(refresh(window, j), j, depth-1)

    zeros = [0]*len(f)
    block((0, 0, zeros, zeros, zeros, [0]), 0, 3)
    assert state == oracle(*leading(k))
    stats["solves"] += 1
    return [v-(2 << b) for v in state]


def group_test(stats):
    for n in range(0, 65):
        peak = 257998897**n//100000000**n
        pace = (280873497**n//100000000**n)//peak
        quota = 2**(n//10)*peak
        assert 2**n*2**(n//3) <= peak
        assert 2**n <= quota <= 3**n <= 3**10*(pace+1)*quota

        def weight(prefix):
            return 2**prefix.count("1") * 3**(n-len(prefix))

        groups = [""]
        for _ in range(n):
            groups = [p for g in groups for p in
                      ([g] if weight(g) <= quota else [g+"0", g+"1"])]
        assert sum(map(weight, groups)) == 3**n
        assert len(groups) <= 3**11*(pace+1)
        assert len(groups)*(1 << n) <= 12*peak
        pos = 0
        for g in groups:
            assert quota <= 3*weight(g) <= 3*quota
            assert pos == int(g or "0", 2) << (n-len(g))
            pos += 1 << (n-len(g))
        assert pos == 1 << n
        stats["groups"] += len(groups)


def check():
    if not __debug__:
        raise RuntimeError("Run this test with assertions enabled.")
    rng = Random(76528)
    stats = Counter()
    for m in range(1, 17):
        for a, b, z, t in product(range(m), repeat=4):
            for c in GUARDS:
                diff = a+b-z-t-c
                assert (diff % m == 0) == any(diff == e*m for e in GUARDS)
                stats["carries"] += 1
    # An omission of the negative guard could falsely turn two low ones
    # into a zero hit. At the old boundary, gap 2 and offset 3 agree only
    # for tests 0 and 1. After doubling with perturbation 2 the gap is 6.
    assert all((2 == c) == (2 == 3+c) for c in (0, 1))
    assert 2 == 3-1 and 2*2+2 == 2*3
    for n, b in product(range(5), [0, 1, 2, 3, 7, 9, 16, 31, 48, 63, 83, 128]):
        limit = (1 << b)-1
        q = 1 << n
        f, g = ([rng.randint(-limit, limit) for _ in range(q)] for _ in range(2))
        f[0], g[-1] = -limit, limit
        assert solve(f, g, b, stats) == oracle(f, g)
        packed = solve([q*v+i for i, v in enumerate(g)], [q*v for v in f], b+n, stats)
        assert list(map(lambda v: divmod(v, q), packed)) == direct(g, f)
    for b in (1, 8, 129, 513):
        limit = (1 << b)-1
        f, g = [-limit]*4, [limit]*4
        assert solve(f, g, b, stats) == [0]*4
    for f, g, b in [([0], [0], 0), ([-7, 7], [7, -7], 3),
                    ([0, -1, -1, 1], [-1, 1, 0, 0], 1)]:
        assert solve(f, g, b, stats, search=True) == oracle(f, g)
    group_test(stats)
    assert stats["skipped"] and stats["duplicates"]
    print("Blockwise checks passed.", dict(stats))


if __name__ == "__main__":
    check()
