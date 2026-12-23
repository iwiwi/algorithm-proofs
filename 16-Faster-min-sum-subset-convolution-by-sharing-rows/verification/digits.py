"""Independent digit-tree and serial filtering tests on integer masks.

Small instances exercise the long-input branch even below its crossover.
For the sample we use the first 128(w+5) primes. For separation, one
path calls the reduced-pool greedy search from precision.py. On the
other path a test oracle picks the smallest separating modulus for
each query by exhaustive enumeration. Neither path estimates running
times. Width, carry, loss and count assertions are checked separately.
"""

from collections import Counter
from itertools import product
from math import prod
from random import Random

from precision import bits, filtered, primes
from reference import submasks


def cuts(s):
    return [(i, s ^ i, 0) for i in submasks(s)]


def direct(f, g):
    return [min((f[i]+g[j], i) for i, j, _ in cuts(s)) for s in range(len(f))]


def rate(width, x, y, rows, stats):
    base = 1 << width
    pool = primes(64*(width+5)-2)
    assert len(pool) == 128*(width+5)
    cache = {p: ([v % p for v in x], [v % p for v in y], base % p) for p in pool}

    def residue(a, p):
        u, v, flag = a
        f, g, h = cache[p]
        return (f[u]+g[v]+flag*h) % p

    def value(a):
        u, v, flag = a
        return x[u]+y[v]+flag*base

    anchors = []
    for row in rows:
        n = len(row)
        assert n
        minimum = min(map(value, row))
        losses = sum(value(a) > minimum+1 for a in row)
        hist = Counter()
        for j, a in enumerate(row):
            p = pool[j % len(pool)]
            assert residue(a, p) == value(a) % p
            hist[p, residue(a, p)] += 1

        def passed(a):
            # Keys absent from the sample have zero counts at all three residues.
            score = 0
            for p in pool[:n]:
                t = residue(a, p)
                score += sum(hist[p, (t+d) % p] for d in (-1, 0, 1))
            if value(a) <= minimum+1:
                assert score >= n-losses
            if n >= len(pool) and 16*losses < n and value(a) > minimum+2:
                assert score*2 < n
            return score*2 >= n

        chosen = []
        for j in range(bits(n)+1):
            if not chosen:
                block = row[:(1 << (j+1))-1]
                assert len(block) <= 4*losses+1
                chosen = [a for a in block if passed(a)][:1]
                stats["ratings"] += len(block)
                stats["prefixes"] += 1
                stats["max_prefix"] = max(stats["max_prefix"], len(block))
        if not chosen:
            stats["fallbacks"] += 1
        anchor = value((chosen or row)[0])
        if n >= len(pool) and n > 16*losses:
            assert minimum-1 <= anchor <= minimum+2
            stats["dominant"] += 1
        anchors.append(anchor)
    return anchors, len(pool)


def lock(x, y, z, w, stats, greedy):
    b = 1 << w
    factors = []
    for tag, carry in product((-1, 1, -1-b, 1-b), (-1, 0, 1)):
        target = [v+tag+carry for v in z]
        if greedy:
            p = filtered(x, y, target, w+5, stats, return_mod=True)
        else:
            diffs = {x[i]+y[j]-v for s, v in enumerate(target) for i, j, _ in cuts(s)}
            diffs.discard(0)
            p = 1
            while any(t % p == 0 for t in diffs):
                p += 1
            stats["direct_searches"] += 1
        factors.append(p)
    modulus = prod(factors)
    for s, r in enumerate(z):
        for i, j, _ in cuts(s):
            for flag, d in product((0, 1), range(-2, 3)):
                diff = x[i]+y[j]+flag*b-r-d
                assert (diff % modulus == 0) == (diff == 0)
                stats["protected"] += 1
    return modulus


def literal(x, y, b, rows):
    minima, active = [], []
    for row in rows:
        totals = [(i, j, x[i]+y[j]+flag*b) for i, j, flag in row]
        m = min(t for _, _, t in totals)
        minima.append(m)
        active.append([(i, j, t-m) for i, j, t in totals if t <= m+1])
    return minima, active


def advance(x, y, lanes, rows, stats, greedy=False):
    w = lanes**2
    b = 1 << w

    def value(a):
        i, j, flag = a
        return x[i]+y[j]+flag*b

    def hit(a, target, mod):
        i, j, flag = a
        return (x[i] % mod + y[j] % mod + flag*(b % mod)) % mod == target % mod

    anchors, count = rate(w, x, y, rows, stats)
    m = lock(x, y, anchors, w, stats, greedy)
    answers = []
    for row, a in zip(rows, anchors):
        far, first = [], {}
        for u in row:
            offsets = [d for d in range(-2, 3) if hit(u, a+d, m)]
            assert len(offsets) <= 1
            if offsets:
                first.setdefault(offsets[0], u)
            else:
                far.append(u)
        compact = far+[first[d] for d in sorted(first)]
        assert set(map(value, row)) == set(map(value, compact))
        minima = []
        for j in range(len(compact)//lanes+1):
            piece = [compact[0]]+compact[j*lanes:(j+1)*lanes]
            minima.append(min(map(value, piece)))
        best = min(minima)
        losses = sum(value(u) > best+1 for u in row)
        assert len(compact) <= 16*losses+count+5
        assert len(minima)*lanes <= len(compact)+lanes
        if len(row) >= count and 16*losses < len(row):
            assert len(far) <= losses
        answers.append(best)
        stats["discarded"] += losses
        stats["removed_from_scan"] += len(row)-len(compact)

    m = lock(x, y, answers, w, stats, greedy)
    active = []
    for row, target in zip(rows, answers):
        keep = [(i, j, d) for i, j, f in row for d in (0, 1) if hit((i, j, f), target+d, m)]
        assert keep and all(t[2] in (0, 1) for t in keep)
        active.append(keep)
    assert (answers, active) == literal(x, y, b, rows)
    return answers, active


def solve(f, g, b, lanes, stats, greedy=False):
    n = len(f).bit_length()-1
    assert len(g) == len(f) == 1 << n and all(abs(u) < 1 << b for u in f+g)
    k = n+b+1
    # Pack the least minimizing mask into the low n bits.
    bias = 1 << (n+b)
    x = [(u << n)+i+bias for i, u in enumerate(f)]
    y = [(u << n)+bias for u in g]
    w = lanes**2
    height = bits(k//w+1)
    m = 1 << height
    assert k <= w*m
    if lanes*w <= k:
        assert lanes <= m and w*m <= 8*k
    levels = [[(x, y)]]
    for depth in reversed(range(height)):
        t = w << depth
        children = []
        for u, v in levels[-1]:
            children += [([a >> t for a in u], [a >> t for a in v]),
                         ([a % (1 << t) for a in u], [a % (1 << t) for a in v])]
        levels.append(children)

    start = [cuts(s) for s in range(len(f))]
    volume = sum(map(len, start))
    assert volume == 3**n
    counter = stats["discarded"]
    states = [start]
    partial = []
    for i, (u, v) in enumerate(levels[-1]):
        assert all(0 <= a < 1 << w for a in u+v)
        ans, after = advance(u, v, lanes, states[-1], stats, greedy and i == m-1)
        assert sum(map(len, after))+stats["discarded"]-counter == volume
        states.append(after)
        partial.append(ans)
        stats["leaves"] += 1

    # Check both the incoming and outgoing list of every internal node.
    for depth in reversed(range(height)):
        radix = 1 << (w << (height-depth-1))
        partial = [[a*radix+b0 for a, b0 in zip(upper, lower)]
                   for upper, lower in zip(partial[::2], partial[1::2])]
        states = states[::2]
        for i, (u, v) in enumerate(levels[depth]):
            assert literal(u, v, radix**2, states[i]) == (partial[i], states[i+1])
            stats["parents"] += 1
    assert [divmod(z-2*bias, 1 << n) for z in partial[0]] == direct(f, g)
    stats["solves"] += 1


def check():
    rng = Random(21411)
    stats = Counter()
    for n, b in product(range(5), [0, 1, 2, 6, 13, 31, 85, 257]):
        z = (1 << b)-1
        f, g = ([rng.randint(-z, z) for _ in range(1 << n)] for _ in range(2))
        if b:
            f[0], g[-1] = -z, z
        solve(f, g, b, 1 if b < 3 else (2 if b < 32 else 4), stats,
              greedy=n == 1 and b == 2)
    for b in [0, 1, 13, 63, 1025]:
        z = (1 << b)-1
        solve([-z]*4, [-z]*4, b, 2 if b < 32 else 4, stats)
        solve([-z, z], [z, -z], b, 4, stats)
    # Genuine large rows with repetition, a late first success, and
    # an unbalanced final prime cycle. Every cut here is disjoint.
    for lanes in [1, 2]:
        w = lanes**2
        m = 128*(w+5)
        low, high = (0, 0, 0), (0, 0, 1)
        for bad in (0, m//32, m//16-1):
            row = [high]*bad+[low]*(m+11-bad)
            advance([0], [0], lanes, [row], stats)
            rng.shuffle(row)
            advance([0], [0], lanes, [row], stats)
        # Trigger the fallback when no candidate reaches half the votes.
        x, y = list(range(4)), [0]*4
        if lanes == 2:
            sample = [(a, 3 ^ a, g) for g in (0, 1) for a in range(4)]
            # Within each flag the four sums are separated by four.
            x = [4*i for i in range(4)]
            rate(w, x, y, [sample*200], stats)
    assert stats["dominant"] >= 12 and stats["fallbacks"] and stats["queries"] == 24
    for n in range(401):
        lanes = 1 << (n//9)
        h = 257998897**n // 100000000**n
        u = 280873497**n // 100000000**n
        assert lanes <= u//h and 3**n <= 3**9*lanes**2*h and (2**n)*lanes**3 <= h
    print("Digit tests passed.", dict(stats))


if __name__ == "__main__":
    check()
