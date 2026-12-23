"""Precision tests. Only the test oracle materializes the weighted cuts.

The two-carry calculation uses exact Euclidean remainders. The tests
use the first 2(b+2) primes within the proved pool and, for a few tiny
instances, the ranked product implementation on the reduced arrays.
"""

from collections import Counter
from functools import cache
from random import Random

from reference import equal, oracle, profiles, profile, schedule, submasks


def bits(x):
    return max(1, x.bit_length())+1


@cache
def primes(b):
    z = bits(b+2)
    top = 1 << (z+2*bits(z)+10)
    assert 2*(10*z)**2*(b+2)*2 < top <= 65536*(b+2)*z*z
    chosen = []
    for v in range(2, top):
        if all(v % p for p in chosen if p*p <= v):
            chosen.append(v)
            if len(chosen) == 2*(b+2):
                return chosen
    raise AssertionError("Insufficient prime pool")


@cache
def incidences(n):
    # Count every order and split, classifying a cut by intersections.
    # This avoids the coordinate permutation in the product implementation.
    cuts = [Counter() for _ in range(1 << n)]
    for (a, b), repeat in profiles(n).items():
        d, _ = profile(n, a, b)
        for mask, copies in schedule(n, a, b).items():
            for s in range(1 << n):
                if s.bit_count() != a+b or (s & mask).bit_count() != d.k:
                    continue
                for t in submasks(s):
                    if t.bit_count() == a and (t & mask).bit_count() == d.x:
                        cuts[s][t] += repeat*copies
                        cuts[s][s ^ t] += repeat*copies
    for s, row in enumerate(cuts):
        assert set(row) == set(submasks(s))
    return cuts


def reports(x, y, z, cuts):
    return [sum(c for t, c in row.items() if x[t]+y[s ^ t] == z[s])
            for s, row in enumerate(cuts)]


def filtered(x, y, z, b, stats, check_products=False, return_mod=False):
    n = len(x).bit_length()-1
    assert len(x) == len(y) == len(z) == 1 << n
    assert all(abs(u) <= 1 << b for u in x+y+z)
    cuts = incidences(n)
    target = reports(x, y, z, cuts)
    choices = primes(b)

    def trial(mod, check):
        a, c, d = ([u % mod for u in arr] for arr in (x, y, z))
        acc = [0]*len(x)
        for offset in (0, mod):
            r = [v+offset for v in d]
            counts = reports(a, c, r, cuts)
            if check:
                assert equal(a, c, r, Counter()) == counts
                stats["product_calls"] += 1
            acc = [u+v for u, v in zip(acc, counts)]
        for s, row in enumerate(cuts):
            assert acc[s] == sum(hits for t, hits in row.items()
                                 if (x[t]+y[s ^ t]-z[s]) % mod == 0)
        stats["trials"] += 1
        return acc

    mod = 1
    noise = sum(trial(1, check_products))-sum(target)
    steps = bits(noise+sum(target))+1
    seen = set()
    for i in range(steps):
        candidates = [(sum(trial(mod*p, False)), p) for p in choices]
        total, p = min(candidates)
        if p in seen:
            stats["repeats"] += 1
        seen.add(p)
        mod *= p
        rest = total-sum(target)
        assert 0 <= 2*rest <= noise
        if rest:
            stats["nonempty"] += 1
        noise = rest
    result = trial(mod, check_products)
    assert not noise and result == target
    stats["queries"] += 1
    return mod if return_mod else result


def refine(f, g, b, stats):
    shift = 1 << b
    h = [0]*len(f)
    for j in reversed(range(b+1)):
        x, y = ([(v+shift) >> j for v in arr] for arr in (f, g))
        c, d = (filtered(x, y, [2*v+o for v in h], b+4, stats) for o in (0, 1))
        h = [2*v+(0 if a else 1 if t else 2) for v, a, t in zip(h, c, d)]
        assert h == oracle(x, y)
    assert [v-2*shift for v in h] == oracle(f, g)
    stats["refinements"] += 1


def grouped(n, f, g, stats):
    m = n//10
    q = 1 << n
    out = []
    for u in range(1 << m):
        for v in range(1 << (n-m)):
            s = (u << (n-m)) | v
            out.append(divmod(min(q*(f[t]+g[s ^ t])+t for t in submasks(s)), q))
    for s, pair in enumerate(out):
        assert pair == min((f[t]+g[s ^ t], t) for t in range(s+1) if t & s == t)
    stats["grouped_outputs"] += len(out)


def split(n, m, f, g, stats):
    """Check global tie breaking with a disjoint-pair leaf implementation."""
    q = 1 << n
    leaves = 0

    def visit(a, b):
        nonlocal leaves
        if len(a) == 1 << m:
            leaves += 1
            out = [None]*len(a)
            for x in range(len(a)):
                for y in submasks((len(b)-1) ^ x):
                    z = x | y
                    value = a[x] + b[y]
                    if out[z] is None or value < out[z]:
                        out[z] = value
            return out
        k = len(a)//2
        u = visit(a[:k], b[:k])
        v = visit(a[k:], b[:k])
        w = visit(a[:k], b[k:])
        return u + list(map(min, v, w))

    raw = visit([q*v+i for i, v in enumerate(f)], [q*v for v in g])
    assert leaves == 3**(n-m)
    assert len(raw) == q
    for s, value in enumerate(raw):
        assert divmod(value, q) == min((f[t]+g[s-t], t)
                                      for t in range(s+1) if s & t == t)
    stats["split_arrays"] += 1
    stats["split_leaves"] += leaves
    stats["split_outputs"] += q


def check():
    if not __debug__:
        raise RuntimeError("Run this test with Python assertions enabled.")
    rng = Random(130976)
    stats = Counter()
    for b in [0, 1, 2, 3, 5, 8, 13, 24, 64, 127, 257, 1025]:
        choices = primes(b)
        assert len(set(choices)) == 2*(b+2)
    for n in range(4):
        for b in [0, 1, 3, 5]:
            p = (1 << b)-1
            f, g = ([rng.randint(-p, p) for _ in range(1 << n)] for _ in range(2))
            f[0], g[-1] = -p, p
            refine(f, g, b, stats)
        q = 1 << n
        filtered([-15+i for i in range(q)], [7-i for i in range(q)],
                 [-8+i for i in range(q)], 4, stats, check_products=n <= 2)
    # Every candidate in the test pool hits a nonzero difference on round one.
    x = primes(8)
    filtered((x*2)[:32], [0]*32, [0]*32, 8, stats)
    p = 1 << 1025
    filtered([p, -p], [p, -p], [-p, p], 1025, stats)
    assert stats["nonempty"] and stats["repeats"]
    for n in [0, 1, 4, 9, 10, 11]:
        q = 1 << n
        grouped(n, [(-p+1 if i % 3 else p-1) for i in range(q)],
                [(0 if i % 2 else -p+1) for i in range(q)], stats)
    for n in range(1025):
        peak = 257998897**n//100000000**n
        rate = 280873497**n//100000000**n
        k = 1 << (n//6)
        d = n//10
        assert 2**n*k*k <= peak
        assert 2**d <= rate//peak
        assert 2**d*3**(n-d) <= 3**30*(k+1)*peak
    for n in range(9):
        q = 1 << n
        for b in (0, 2, 1025):
            z = (1 << b)-1
            f, g = ([rng.choice((-z, 0, z)) for _ in range(q)] for _ in range(2))
            for m in range(n+1):
                split(n, m, f, g, stats)
    print("Precision and grouping checks passed.", dict(stats))


if __name__ == "__main__":
    check()
