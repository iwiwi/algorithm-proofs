"""Check the paper's numerical example and three enumeration obstacles."""

from bisect import bisect_left

from guide import Index
from oracle import answer


def worked_example():
    p = (3, 4, 11, 12, 1, 5, 8, 9, 10, 7, 2, 6)
    n = 16
    rectangle = 5, 11, 1, 8
    assert answer(p, rectangle) == Index(p, debug=True).ask(rectangle) == 3
    columns = ((0, 4), (5, 6), (7, 7), (8, 8), (9, 16))
    rows = ((1, 5, 5, 8, 9), (1, 5, 5, 8, 9), (1, 5, 5, 5, 9),
            (1, 1, 5, 5, 9)) + ((1, 1, 1, 1, 9),)*12
    # The four left letters increase and the first one is 1.
    for x, row in enumerate(rows):
        for (low, high), site in zip(columns, row):
            for b in range(low, high+1):
                def score(t):
                    left = answer(p, (5, 8, 1, t))
                    right = answer(p, (9, min(8+x, 12), t+1, b))
                    return left + n*(t in p[4:8]) + n-max(t, b) + right

                assert site == max(range(1, n+1), key=score)
    # Trace the two decisions at the root for the worked query.
    def right_jumps(x, b):
        # Reflect the prefix, excluding the floor and values below it.
        y = n-b
        letters = (n+1-z for z in reversed(p[8:8+x]) if z <= b)
        return set(range(1, y+1)) | jumps(letters)

    def turn(t, witness, query):
        for v in range(n-t+1, n+1):
            if (v in witness) != (v in query):
                return "left" if v in query else "right"
        return "right"

    query = right_jumps(3, 8)
    assert query == set(range(1, 9)) | {10}
    assert turn(5, query, query) == "right"
    assert turn(5, query, right_jumps(2, 4)) == "left"
    assert turn(5, query, right_jumps(2, 9)) == "right"
    last = right_jumps(15, 16)
    assert last == {7, 15} and turn(9, last, query) == "left"

    def price(t):
        return (answer(p, (5, 8, 1, t)) + n*(t in p[4:8]) +
                sum(v <= n-t for v in query))

    assert max(range(5, 9), key=price) == 5
    assert max(range(9, 13), key=price) == 9
    assert price(5) == price(9) == 27
    assert price(5)-24 == 3
    # The two windows in the later example use a common stored row.
    active = [{x for x, row in enumerate(rows)
               if any((t-1)//4 == atom for t in row)} for atom in range(4)]
    ends = [max(a) for a in active if a]
    assert ends == [15, 3, 15]
    at = min(x for x in ends if x >= 2)
    assert at == 3 and right_jumps(2, 8) == query
    for a, t, cap, expected, direction in [(0, 8, 8, 5, "right"), (8, 12, 16, 9, "left")]:
        found, site = max((c[1], s) for c, s in zip(columns, rows[at]) if s <= t)
        assert (found, site) == (cap, expected)
        mask = right_jumps(at, cap)
        extra = {i for i in query-mask if n-t < i <= n-a}
        assert bool(extra) == (t == 12)
        assert turn(site, mask, query) == direction
    from moments import moments
    assert moments([1, 0, 1]) == moments([0, 2, 0])
    print("Worked example, all 272 table entries and both searches agree")


def quadratic(p):
    def interval(l, r):
        return list(range(l+1, r+1))

    word = (interval(5*p, 7*p) + interval(2*p, 3*p) + interval(4*p, 5*p) +
            interval(0, 2*p) + interval(3*p, 4*p))
    assert sorted(word) == interval(0, 7*p)
    found = set()
    for x in range(p+1):
        for j in range(p+1):
            values = [answer(word, (1, 6*p+x, t+1, 6*p+j)) for t in range(3*p+1)]
            assert values == [max(p+j, p+min(p, 3*p-t), x+max(0, 2*p-t))
                              for t in range(3*p+1)]
            drops = tuple(i for i in range(1, len(values)) if values[i-1] > values[i])
            assert drops == tuple(interval(0, x) + interval(2*p, 3*p-j))
            found.add(drops)
    assert len(found) == (p+1)**2
    print("Right word", 7*p, "distinct restrictions", len(found))


def jumps(sequence):
    tails = []
    for value in sequence:
        i = bisect_left(tails, value)
        tails[i:i+1] = [value]
    return set(tails)


def adjacent(p):
    q = p*p
    fillers = list(range(1, q-p+1))
    blocks, low = [], []
    cursor = q-p
    for length in reversed(range(1, p+1)):
        blocks.append(list(range(cursor+1, cursor+length+1)))
        cursor += length+1
        low.append(cursor)
    middle = list(range(cursor+1, cursor+q+1))
    high = list(range(cursor+q+1, cursor+2*q+1))
    initial = list(range(cursor+2*q+1, cursor+3*q+1))
    left = initial + middle + high + fillers + low
    right = [v for block in reversed(blocks) for v in block]
    length = len(left) + len(right)
    n = 1 << (length+1).bit_length()
    assert sorted(left + right) == list(range(1, length+1))
    assert len(left) == n//2

    def winner(f, drops, cap):
        # Both tested caps include all right letters. Scan every padded site.
        a, b = 0, len(drops) + n-cap
        score, site = -1, None
        for t in range(1, n+1):
            a += t in f
            b -= t in drops or t > cap
            current = a + b + n*(t in f)
            if current > score:
                score, site = current, t
        return site, score-2*n+cap

    pairs = set()
    for h in range(p+1):
        prefix = right[:h*(h+1)//2]
        drops = {-t for t in jumps(-v for v in reversed(prefix))}
        assert drops == {b[0] for b in blocks[p-h:]}
        v = low[p-h-1] if h < p else fillers[-1]
        for k in range(1, q+1):
            f = jumps(left[2*q-k:])
            assert f == set(fillers + low + high[q-k:])
            u = high[q-k]
            assert winner(f, drops, u-1) == (v, q)
            assert winner(f, drops, u) == (u, q+1)
            pairs.add((v, u))
    assert len(pairs) == q*(p+1)
    print("Permutation", length, "root cut", len(left), "distinct pairs", len(pairs))


def thresholds(p):
    n, width, z = 5*p-1, 8*p, 2*p+1
    top = list(range(3*p+1, 4*p+1))
    low = list(range(z+1, 3*p+1))
    fill = list(range(1, z)) + list(range(4*p+1, n+1))
    word = fill + top + [z] + low
    assert sorted(word) == list(range(1, n+1)) and n-len(low) == 4*p
    assert 1 << (n+1).bit_length() == width
    pairs = set()
    for i in range(1, p):
        at = len(fill)+i
        sites = range(z, 4*p+1)
        # Derive the left profile by filtering and quadratic DP at each cap.
        left = {t: answer(word, (at, 4*p, 1, t)) for t in range(z-1, 4*p+1)}
        marks = {t for t in sites if left[t] > left[t-1]}
        assert marks == {z, *top[i:]}
        for x in range(p-i):
            def winner(b):
                def score(t):
                    # All right letters are increasing.
                    size = max(0, min(z+x, b)-t)
                    return left[t]+width*(t in marks)+width-max(t, b)+size

                return max(sites, key=score)

            start = 3*p+i+x+1
            assert all((winner(b) > 3*p) == (b >= start) for b in range(width+1))
            pairs.add((x, start))
    assert len(pairs) == p*(p-1)//2
    print("Permutation", n, "row and threshold pairs", len(pairs))


def schedules():
    from guide import tuning, wide_limit

    # Heights much larger than any test permutation. Here the two caps differ.
    for h in [*range(1, 32769), 1 << 1000, 1 << 50000]:
        j = wide_limit(h, False)
        m = wide_limit(h, True)
        assert min(j, 4) <= m <= j
        k, u = tuning(h, "star")
        assert k <= h+1 and m*(2*k+1-m) >= 2*h
        assert h//u+1 <= 2*(m+2)
    assert wide_limit(32767, False) == 5
    assert wide_limit(32767, True) == 4
    print("Both wide schedules checked at 32,770 heights")


if __name__ == "__main__":
    schedules()
    worked_example()
    for size in (1, 2, 3, 4, 8):
        quadratic(size)
    for size in (2, 4, 8, 16):
        adjacent(size)
        thresholds(size)
