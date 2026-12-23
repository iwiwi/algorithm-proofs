"""Independent checks for the digit algorithm with an additive exponential bound.

The short-equation routine uses the same parity and halving rule, with
early exits at fixed points and cycles. Fraction-free elimination checks
the resulting rank independently. Whole convolutions are compared to
direct submask enumeration. The full digit count is tested both below and
above the gate. Other cases use shorter streams to exercise denser rows.
"""

from collections import Counter
from math import gcd
from random import Random


def rank(rows):
    """Rational rank by integer row operations, independent of parity."""
    first = {}
    for v in rows:
        v = list(v)
        for j, p in sorted(first.items()):
            if v[j]:
                v = [p[j]*x - v[j]*y for x, y in zip(v, p)]
                d = gcd(*v)
                if d:
                    v = [x//d for x in v]
        if any(v):
            first[next(j for j, x in enumerate(v) if x)] = v
    return len(first)


def select(rows, m, stats):
    pivots = []
    chosen = []
    limit = 8*4**m
    rounds = (2*m+5)*(m+1)
    assert (2*limit+1)**m < 2**rounds
    for index in reversed(range(len(rows))):
        z = tuple(rows[index])
        assert len(z) == m and all(abs(t) <= 8 for t in z)
        seen = set()
        for i in range(rounds+1):
            if z in seen:
                stats['cycles'] += 1
                break
            seen.add(z)
            for p, v in pivots:
                if z[p] % 2:
                    z = tuple(a-b for a, b in zip(z, v))
            assert all(z[p] % 2 == 0 for p, _ in pivots)
            assert all(abs(t) <= 2*8*4**len(pivots) for t in z)
            j = next((j for j, t in enumerate(z) if t % 2), None)
            if j is not None:
                # Lean freezes the state in this case until the last clear.
                pivots.append((j, z))
                chosen.append(index)
                stats['longest'] = max(stats['longest'], i)
                break
            if not any(z) or i == rounds:
                break
            z = tuple(t//2 for t in z)
        assert len(chosen) <= m
    stats['matrices'] += 1
    return chosen[::-1]


def test_rank(stats, rng):
    for m in range(11):
        for _ in range(18):
            rows = [[rng.randint(-8, 8) for _ in range(m)]
                    for _ in range(rng.randint(0, 2*m+4))]
            rows += rows[:2] + [[0]*m]
            keep = select(rows, m, stats)
            assert len(keep) == rank(rows) == rank(rows[i] for i in keep)
    # The last independent pivot becomes visible only after 3(m-1)
    # divisions. One pass over the field with two elements would fail.
    for m in [2, 5, 10, 20, 33]:
        chain = [[int(i == j)-8*int(i+1 == j) for j in range(m)] for i in range(m-1)]
        rows = [[1]+[0]*(m-1)] + chain[::-1]
        assert len(select(rows, m, stats)) == rank(rows) == m
        assert stats['longest'] >= 3*(m-1)
    assert select([[1], [3]], 1, stats) == [1] and stats['cycles']


def equation(a, b, gap, length):
    row = [-gap, a[2]-b[2]] + [0]*(2*length)
    for sign, (i, j, _) in [(1, a), (-1, b)]:
        row[2+i] += sign
        row[2+length+j] += sign
    return row


def step(x, y, base, rows, stats):
    values = lambda a: x[a[0]]+y[a[1]]+base*a[2]
    fx, gy, r = [v % 3 for v in x], [v % 3 for v in y], base % 3
    residues = lambda a: (fx[a[0]] + gy[a[1]] + r*a[2]) % 3
    predicted, tests, matrix = [], [], []
    for items in rows:
        b = items[0]
        guesses = [(residues(a)-residues(b)+1) % 3-1 for a in items]
        for a, c in zip(items, guesses):
            matrix.append(equation(a, b, c, len(x)))
            tests.append((a, b, c))
        predicted.append(guesses)

    short = select(matrix, 2+2*len(x), stats)
    ok = all(values(tests[i][0])-values(tests[i][1]) == tests[i][2] for i in short)
    assert ok == all(values(a)-values(b) == c for a, b, c in tests)
    stats['selected'] += len(short)
    stats['equations'] += len(tests)
    stats['passed' if ok else 'failed'] += 1
    result, after, lost = [], [], 0
    for items, guesses in zip(rows, predicted):
        if ok:
            z = min(guesses)
            v = values(items[0])+z
            gaps = [g-z for g in guesses]
        else:
            v = min(map(values, items))
            gaps = [values(a)-v for a in items]
        assert v == min(map(values, items))
        assert gaps == [values(a)-v for a in items]
        result.append(v)
        after.append([(a[0], a[1], g) for a, g in zip(items, gaps) if g <= 1])
        lost += len(items)-len(after[-1])
        assert after[-1] and all(a[2] in (0, 1) for a in after[-1])
    assert ok or lost > 0
    stats['losses'] += lost
    return result, after, ok


def exact(f, g):
    # Integer submasks in ascending order, independent of the digit rows.
    return [min((f[i]+g[s-i], i) for i in range(s+1) if i & s == i)
            for s in range(len(f))]


def compare(f, g, b, stats, rng, forced=None):
    n = len(f).bit_length()-1
    assert all(abs(z) < 1 << b for z in f+g)
    width = n+b+1
    m = 8**n if forced is None else forced
    u = width//m+1
    if forced is None:
        assert width <= m*u <= width + m
        if b >= 2**(n*n+3*n):
            assert u >= 2**(n*n) and m*u <= 2*width
            stats['above'] += 1
        else:
            stats['below'] += 1
    bias, base = 1 << (n+b), 1 << u
    x = [bias+(z << n)+i for i, z in enumerate(f)]
    y = [bias+(z << n) for z in g]
    assert all(0 <= a < 1 << width for a in x+y)
    rows = [[] for _ in f]
    for i in range(len(f)):
        for j in range(len(g)):
            if not (i & j):
                rows[i | j].append((i, j, 0))
    for items in rows:
        rng.shuffle(items)
    assert sum(map(len, rows)) == 3**n
    result = [0]*len(f)
    failures = 0
    for index in reversed(range(m)):
        digit = lambda seq: [(a >> (u*index)) & (base-1) for a in seq]
        before = sum(map(len, rows))
        mins, rows, ok = step(digit(x), digit(y), base, rows, stats)
        result = [base*z+v for z, v in zip(result, mins)]
        failures += not ok
        assert sum(map(len, rows)) <= before-(not ok)
    assert failures <= 3**n and failures*3**n <= 9**n
    if forced is None:
        assert failures*3**n <= m*2**n
    answer = [divmod(z-2*bias, 2**n) for z in result]
    assert answer == exact(f, g)
    stats['arrays'] += 1


def check_budget():
    # The proof can absorb every fixed pair of degrees. These
    # are arithmetic tests of its formulas around both cutoffs.
    seen = 0
    for n in range(49):
        for e in (2, 3, 7, 27):
            m = 8**n
            a = 2**(2*e+1)
            t = 2**((2*e+3)*n)
            need = 2*(4**n+2)**e
            assert need*m <= a*t
            for k in {1, m, m+1, max(1, m-1), max(1, t-1), t, t+1, 2*t+3}:
                w = k//m+1
                z = n+a if k >= t else n+a*t
                assert k <= m*w <= k+m and need <= (z+2)*(w+1)
                for degree in (0, 1, 4, 9):
                    cost = (z+2)**degree*(2**n*k+1)
                    cap = 2*(n+a+2)**degree*(2**n*(k+t**(degree+1))+1)
                    assert cost <= cap
                    seen += 1
    return seen


def check():
    rng, stats = Random(470935), Counter()
    test_rank(stats, rng)
    # All residues alias. The true spread is three.
    items = [[(0, 1, 0), (1, 0, 0)]]
    assert not step([0, 3], [0, 0], 8, items, stats)[2]
    # Correct predictions can still discard one endpoint.
    row = [[(1, 2, 0), (2, 1, 0), (0, 3, 0)]]
    ans, rows, ok = step([3, 2, 1, 0], [0]*4, 8, row, stats)
    assert ok and ans == [1] and len(rows[0]) == 2
    for n in range(4):
        b = 2**(n*n+3*n)
        h = 2**b-1
        size = 2**n
        compare([-h]*size, [h]*size, b, stats, rng)
        compare([rng.randint(-h, h) for _ in range(size)],
                [rng.randint(-h, h) for _ in range(size)], b+1, stats, rng)
    for n, b in [(0, 0), (1, 0), (1, 14), (1, 15), (2, 0), (2, 1), (2, 61), (2, 1023),
                 (3, 0), (3, 21)]:
        size, h = 2**n, 2**b-1
        compare([rng.choice([-h, h, 0]) for _ in range(size)],
                [rng.randint(-h, h) for _ in range(size)], b, stats, rng)
    for n in range(6):
        for b in [0, 2, 7, 53, 257, 4097]:
            size, h = 2**n, 2**b-1
            f = [rng.randint(-h, h) for _ in range(size)]
            g = [rng.choice([-h, h, 0]) for _ in range(size)]
            compare(f, g, b, stats, rng, 8)
            compare([-h]*size, [-h]*size, b, stats, rng, 2)
    print(f"Verified 204 rank tests through dimension 33 and {stats['arrays']} arrays "
          f"({stats['above']} full runs at or above the threshold and "
          f"{stats['below']} full runs below it).")
    assert (stats['above'], stats['below']) == (8, 10)
    print(f"Checked {check_budget()} numerical cases of the additive cost estimate.")
    print(f"Checked {stats['selected']} of {stats['equations']} equations, "
          f"{stats['passed']} passing digits, {stats['failed']} fallbacks, "
          f"{stats['losses']} permanent removals, "
          f"up to {stats['longest']} halvings before a pivot.")


if __name__ == '__main__':
    check()
