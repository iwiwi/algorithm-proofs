"""Independent inversion-vector tests with tiny parameters that force counter wrap."""
from itertools import permutations, product
from random import Random

if not __debug__:
    raise RuntimeError("Run vector checks without Python optimization")


def brute(a):
    return [sum(x > y for x in a[:i]) for i, y in enumerate(a)]


def strip(a, b, d, cap, arity, batch):
    assert 2 * d * d <= cap
    rows = [[] for _ in range(len(a) // (b * d))]
    for x in a:
        u = x // b
        rows[u // d].append(u % d * cap)
    e = d
    while e > 1:
        k = min(e, arity)
        e //= k
        radix = e * cap
        new = []
        for row in rows:
            assert len(row) == b * e * k
            buckets = [[] for _ in range(k)]
            p = [0] * k
            for offset in range(0, len(row), batch):
                pack = row[offset:offset + batch]
                tags = [x // radix for x in pack]
                for i, word in enumerate(pack):
                    t = tags[i]
                    add = p[t] + sum(y > t for y in tags[:i])
                    v = (word // cap) * cap + (word + add) % cap
                    assert v // radix == t
                    buckets[t].append(v % radix)
                p = [(v + sum(y > t for y in tags)) % cap for t, v in enumerate(p)]
            new.extend(buckets)
        rows = new
    seen = [0] * len(rows)
    g = [0] * len(rows)
    recovered = []
    for x in a:
        u = x // b
        r = u % d
        residue = rows[u][seen[u]]
        upper = g[u] + d * d
        assert residue < cap and upper + cap >= residue
        exact = upper - ((upper + cap - residue) % cap)
        assert exact >= 0
        recovered.append(exact)
        slot = seen[u] % d
        if slot < r:
            g[u - r + slot] += d
        seen[u] += 1
    return recovered


def vector(keys, z, h, batch):
    n = len(keys)
    k = max(1, n.bit_length())
    size = 1 << k
    a = list(range(size))
    for r, i in enumerate(sorted(range(n), key=keys.__getitem__)):
        a[i] = r
    ans = [0] * size
    for j in range(0, k, z):
        f = strip(a, 1 << j, 1 << min(k - j, z), 1 << (3 * z), 1 << h, batch)
        ans = [x + y for x, y in zip(ans, f)]
    assert not any(ans[n:])
    return ans[:n]


def dominance(data, queries):
    # Weak inequalities in both coordinates. Data at an x tie come first.
    events = sorted((x, color, i, -y)
                    for color, points in enumerate((data, queries))
                    for i, (x, y) in enumerate(points))
    by_y = [v * 2 + 1 - color for x, color, i, v in events]
    all_counts = vector(by_y, 2, 1, 3)
    selected = [(i, out, v) for (_, color, i, _), out, v in zip(events, all_counts, by_y)
                if color]
    sub = vector([v for i, out, v in selected], 2, 1, 3)
    ans = [0] * len(queries)
    for (i, out, v), z in zip(selected, sub):
        ans[i] = out - z
    return ans


def main():
    rng = Random(735181)
    count = 0
    for n in range(9):
        for p in permutations(range(n)):
            want = brute(p)
            assert vector(p, 2, 1, 3) == want
            count += 1
    ties = 0
    for p in product(range(3), repeat=7):
        assert vector(p, 1, 1, 2) == brute(p)
        ties += 1
    wraps = 0
    for k in range(5, 12):
        n = (1 << k) - 1
        patterns = [list(range(n)), list(reversed(range(n))),
                    list(range(1, n, 2)) + list(range(0, n, 2)),
                    [rng.randrange(12) for _ in range(n)],
                    rng.sample(range(n), n)]
        for p in patterns:
            want = brute(p)
            for z, h, batch in [(1, 1, 8), (2, 1, 7), (3, 2, 64), (4, 3, 100)]:
                assert vector(p, z, h, batch) == want
                wraps += 1
    for i in range(512):
        def points():
            return [(rng.randrange(8), rng.randrange(8)) for _ in range(rng.randrange(32))]
        data, queries = points(), points()
        assert dominance(data, queries) == [
            sum(x <= a and y <= b for x, y in data) for a, b in queries]
    print(f"Vector reference passed {count} permutations, {ties} tied inputs, "
          f"{wraps} structured cases and 512 offline dominance tests.")


if __name__ == "__main__":
    main()
