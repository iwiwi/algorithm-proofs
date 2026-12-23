"""Check the small-space construction independently.

Universal power tests use the full parameters. To exercise the two
nontrivial covers at tiny dimensions, use reduced color counts in
the task generator. Masks are integers. The harness stores all the
pass assignments and oracle answers for comparison.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

from reference import Dims, assignments, chart, cover, factors, frequency, locations
from reference import oracle, packed, slack, weight

PATTERNS = (
    (2198, 261, 569, 163, 265, 521178, 260770, 57996816008931864937631670759546839929937988103383, 3000000),
    (3344, 398, 863, 248, 402, 522877, 260096, 5119185379708993925748974871632270731640462478293205871687976063832451354940, 2999999),
    (3425, 408, 882, 254, 412, 523834, 259717, 349193434033301613588087655168237313222082107814709600216314912586568329425123, 2999972),
    (3183, 381, 813, 236, 382, 527936, 258095, 1159072878617468265071704574289610256580617646590221051534537613499127529, 2999929),
    (2673, 326, 660, 198, 319, 544673, 251524, 3292698764332639136679294921528334133117907762152788579469162, 2999626),
    (310, 38, 72, 23, 40, 566045, 243243, 10435097, 2997147),
    (82, 10, 16, 6, 14, 621773, 222222, 71, 2981772),
    (55, 7, 11, 3, 11, 627794, 220000, 17, 2898645),
    (153, 18, 45, 12, 11, 478907, 277778, 2910, 2944978),
    (55, 7, 14, 3, 6, 548584, 250000, 17, 2865700),
)

def passes(n):
    return 2706927**n // 2000000**n + 1


def unit(n):
    return (1053514**n // 1000000**n + 1) * 2**n


def ways(a, b, c):
    return comb(a+b+c, c)*comb(a+b, a)


def entropy_power(a, b, c):
    return F((a+b+c)**(a+b+c), a**a*b**b*c**c)


def prices():
    assert 4*1023**2048 < 1024**2048
    assert F(2851700, 1000000) < F(2706927, 1000000)*F(1053514, 1000000) < F(2851786, 1000000)
    for i, n, value in ((19, 100, 2851700), (61, 125, 2851700), (197, 1000, 2865700),
                        (49, 200, 2944978), (1669, 5000, 2999999), (1677, 5000, 2999972),
                        (1683, 5000, 2999929), (213, 625, 2999626), (177, 500, 2997147),
                        (193, 500, 2981772), (23, 50, 2898645)):
        assert (2*n*10**6)**n < (2*i*value)**i * ((n-i)*value)**(n-i)
    for n, a, b, x, z, u, q, mult, growth in PATTERNS:
        m, k, d = 2*a+b, 2*x, 2*x+z
        assert 10 <= n <= 3500 and m+d <= n <= 2*(m+d) and k <= 512
        price = 1023 * 2**(n-10)
        left, move = factors(u, u, 500000, q)
        pref, suff = entropy_power(a, b, a), entropy_power(x, x, z)
        assert F(2*growth, 2706927)**n < pref*suff
        assert mult == 1053514**n // 1000000**n
        save = (price*mult*pref.denominator-1)//(pref.numerator*2**d)
        assert 1 <= save and pref*2**d*save < price*mult
        assert max(3**m * 2**k, 2**(m+d+k), 3**d) < price
        layer = F(d**d, k**k * z**z)
        offer = F(d**d, x**x * (x+z)**(x+z))
        assert pref*max(2**k, layer, offer) < price
        assert max(3**m * 2**d, 2**(m+d+2*k)) < price*mult
        assert 5**m*2**(d+k) < price*mult*save*2**m
        for i, v in enumerate((left, move)):
            assert sum(v)**m * suff * (2**k if not i else 1) < price*mult*save*2**m*weight(v, a, b, a)
        for r in (0, 1, 2, 7):
            cap = 2*(price*mult)**r
            s = (save**r).bit_length()-1
            choices = comb(k*r, x*r)
            post = ways(x*r, x*r, z*r)
            entries = comb(m*r, b*r)*2**((m-b+d)*r)
            rows = comb(m*r, b*r)*2**((m-b)*r)
            elig = min(rows, ways(a*r, b*r, a*r))
            stock = max(rows*2**(k*r), rows*comb(d*r, x*r), elig*comb(d*r, k*r))
            room = (3**(m*r) + 2**((m+d+k)*r) + stock + 3**(d*r)
                    + cap//(mult**r + 1) + 1)
            assert cap <= (mult**r + 1)*room and entries*(1 << s) <= cap
            assert room <= 8*price**r
            assert room * 4**((choices.bit_length()-1)//67108864) <= 8*2**(n*r)
            assert 5**(m*r)*2**(d*r)*choices <= cap*2**(s+m*r)
            for i, v in enumerate((left, move)):
                fee = sum(v)**(m*r) * post * (choices if not i else 1)
                assert fee <= cap*2**(s+m*r)*weight(v, a*r, b*r, a*r)


def check_ranks(stats):
    def check(n, a, b):
        c = n-a-b
        w = ways(a, b, c)
        light = w <= unit(n) * passes(n)
        if 1000*a <= 197*n:
            p = 9
        elif 200*c <= 49*n:
            p = 8
        else:
            cells = (3331, 3323, 3317, 3296, 3210, 3070, 2700, 0)
            p = next(i for i, k in enumerate(cells) if 10000*b >= k*n)
        q, A, B, x, z, *_, growth = PATTERNS[p]
        r = n//q
        if 100*min(a, c) <= 19*n or 125*max(b, c) >= 61*n:
            assert light
        else:
            active = ((A+x)*r, (B+x)*r, (A+z)*r)
            assert all(u <= v for u, v in zip(active, (a, b, c)))
            assert w*10**(6*n) <= growth**n
            v = ways(A*r, B*r, A*r) * ways(x*r, x*r, z*r)
            assert w <= v*passes(n)*3**3500*(n+1)**4
            if not light and r:
                stats['large_pattern_' + str(p)] += 1
        stats['rank_checks'] += 1

    for n in range(50):
        for a in range(n//2+1):
            for b in range(a, n-a+1):
                check(n, a, b)
    bounds = [F(k, 10000) for k in (1900, 1970, 2450, 2560, 2700, 3070, 3150, 3210, 3296,
                                      3317, 3323, 3331, 3338, 3354, 3366, 3408, 3540,
                                      3770, 3860, 4600, 4880)]
    for n in sorted({k+d for k, *_ in PATTERNS for d in (-1, 0, 1)} | {3500, 3020, 4050}):
        for f in bounds:
            for u in range(int(f*n)-1, int(f*n)+2):
                for a in {u//2, (n-u)//2, min(u, n-2*u), max(0, n//3-2)}:
                    if 0 <= a <= u and a+u <= n:
                        check(n, a, u)
                check(n, (n-u)//2, n-u-(n-u)//2)
                if u <= (n-u)//2:
                    check(n, u, (n-u)//2)
        q = passes(n)
        assert (1 << n) >= q-1
        assert (q+1)*unit(n) <= 6*(2851786**n//1000000**n+1)
        assert q*unit(n)*1000000**n >= 2851700**n
    assert all(stats['large_pattern_' + str(i)] for i in range(len(PATTERNS)))


def colors(counts):
    a, b, c = counts
    rows = [(u, v) for u, v in assignments(a+b+c) if u.bit_count() == a and v.bit_count() == b]
    assert len(rows) == ways(a, b, c)
    return rows


def difference(a, b):
    return tuple(i-j for i, j in zip(a, b))


def direct(counts, parts):
    n = sum(counts)
    for first in product(*(range(c+1) for c in counts)):
        if sum(first) != n//2:
            continue
        l, r = colors(first), colors(difference(counts, first))
        step = len(l)//len(parts)+1
        for j, out in enumerate(parts):
            page = l[j*step:(j+1)*step]
            assert len(page)*len(r) <= 3*unit(n)
            for (a, b), (x, y) in product(page, r):
                out.add((a | x << (n//2), b | y << (n//2)))


def inflate(order, u):
    return sum(1 << k for i, k in enumerate(order) if u >> i & 1)


def jobs(counts, pref, suff, parts, stats):
    """Use an enumeration order with all copies of an identical task consecutive."""
    n = sum(counts)
    active = tuple(i+j for i, j in zip(pref, suff))
    m = sum(active)
    a, b = cover(counts, active), cover(active, suff)
    fixed = colors(difference(counts, active))
    length = sum(a.values())*sum(b.values())*len(fixed)
    vol = ways(*pref) * ways(*suff)
    assert ways(*counts)*frequency(counts, active)*frequency(active, suff) == (
        comb(n, m)*comb(m, sum(suff))*vol*len(fixed))
    assert length*vol <= slack(n, 2)*slack(m, 2)*ways(*counts)
    step = length//len(parts)+1
    start = 0
    for d, e, (u, v) in product(a.keys(), b.keys(), fixed):
        active_bits = locations(n, d)
        locked, unlocked = active_bits[:n-m], active_bits[n-m:]
        order = [unlocked[i] for i in locations(m, e)]
        f, g = inflate(locked, u), inflate(locked, v)
        limit = start + a[d]*b[e]
        for j in range(start//step, (limit-1)//step + 1):
            assert j < len(parts)
            parts[j].add((tuple(order), f, g, pref, suff))
        start = limit
        stats['unique_jobs'] += 1
    assert start == length


def local_rows(task):
    order, f, g, pref, suff = task
    for (a, b), (x, y) in product(colors(pref), colors(suff)):
        yield f | inflate(order, a | x << sum(pref)), g | inflate(order, b | y << sum(pref))


def probe(task, data, stats, full=False):
    order, f, g, pref, suff = task
    m, d = sum(pref), sum(suff)
    dims = Dims(m, d, suff[0]+suff[1], pref[0], pref[1], suff[0])
    arrays = [[None]*(1 << (m+d)) for _ in range(3)]
    domain = sum(1 << k for k in order)
    for t, row, frozen in zip(data, arrays, (f, g, f | g)):
        for i, v in enumerate(t):
            if i & ~domain == frozen:
                k = packed(order, i)
                assert row[k] is None
                row[k] = v
        assert None not in row
    counts = chart(arrays, dims, 0, stats, full, 1, 32 if not full else 8)
    out = {f | g | inflate(order, i) for i, c in enumerate(counts) if c}
    x, y, z = data
    assert out == {a | b for a, b in local_rows(task) if x[a]+y[b] == z[a | b]}
    stats['restricted_charts'] += 1
    return out


def refinement(f, g, groups, stats, tasks=None):
    shift = 1 << max(abs(x).bit_length() for x in f+g)
    expected = oracle(f, g)
    merged = [2*shift-1]*len(f)
    for j, pairs in enumerate(groups):
        h = [0]*len(f)
        for k in reversed(range(shift.bit_length())):
            x, y = [[(u+shift) >> k for u in r] for r in (f, g)]
            votes = [set(), set()]
            for a, b in pairs:
                target = x[a]+y[b]-2*h[a | b]
                if target == 0 or target == 1:
                    votes[target].add(a | b)
            if tasks is not None:
                for offset in (0, 1):
                    z = [2*v+offset for v in h]
                    actual = set()
                    for job in tasks[j]:
                        actual.update(probe(job, (x, y, z), stats))
                        actual.update(probe(job, (y, x, z), stats))
                    assert actual == votes[offset]
                    votes[offset] = actual
                    stats['adaptive_votes'] += 1
            h = [2*v+(0 if i in votes[0] else 1 if i in votes[1] else 2)
                 for i, v in enumerate(h)]
        actual = [v-2*shift for v in h]
        assert all(abs(v) < 2*shift and v >= e for v, e in zip(actual, expected))
        assert all(actual[a | b] <= f[a]+g[b] for a, b in pairs)
        merged = list(map(min, actual, merged))
        stats['empty_passes'] += not pairs
    assert merged == expected
    stats['batched_instances'] += 1


def run(stats):
    rng = Random(33309)
    for n in range(9):
        width = 1 << n
        bits = list(assignments(n))
        small = [set() for _ in range(passes(n))]
        tasks = [set() for _ in small]
        mixed = [set() for _ in small]
        for a in range(n//2+1):
            for b in range(a, n-a+1):
                counts = a, b, n-a-b
                assert ways(*counts) <= unit(n)*passes(n)
                direct(counts, small)
                rest = tuple(t//4 for t in counts)
                active = difference(counts, rest)
                suffix = tuple(t//2 for t in active)
                jobs(counts, difference(active, suffix), suffix, tasks, stats)
        used = set()
        for j, part in enumerate(tasks):
            for task in part:
                mixed[j].update(local_rows(task))
                used.add(task)
        for group in (small, mixed):
            for rows in group:
                rows.update((b, a) for a, b in tuple(rows))
            assert set().union(*group) == set(bits)
            for b in (0, 3, 64, 257):
                z = 2**b-1
                f, g = [[rng.choice((-z, -z, 0, z)) for _ in range(width)] for _ in range(2)]
                refinement(f, g, group + [set()], stats)
                if b == 3 and group is mixed and n <= 4:
                    refinement(f, g, group + [set()], stats, tasks + [set()])
                if b == 3:
                    refinement([width*v+i for i, v in enumerate(f)],
                               [width*v for v in g], group, stats)
        tests = rng.sample(sorted(used), min(15, len(used)))
        for j, task in enumerate(tests):
            data = tuple([rng.randrange(-5, 6) for _ in range(width)] for _ in range(3))
            probe(task, data, stats, j == 0 and n <= 4)
            probe(task, ([0]*width,)*3, stats)
        stats['ordered_cuts_checked'] += len(bits)

    # A nonempty frozen part and two nonempty, genuinely mixed active parts.
    task = ((6, 1, 0, 4, 3, 5), 1 << 2, 0, (1, 1, 1), (1, 1, 1))
    sample = tuple([rng.randrange(-7, 8) for _ in range(128)] for _ in range(3))
    for data in (sample, ([0]*128,)*3):
        probe(task, data, stats, full=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run this test with Python assertions enabled.')
    counts = Counter()
    prices()
    check_ranks(counts)
    run(counts)
    print('Pass bounds and comparisons passed.', dict(counts))
