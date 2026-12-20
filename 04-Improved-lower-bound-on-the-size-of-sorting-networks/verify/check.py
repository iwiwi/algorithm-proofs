#!/usr/bin/env python3
"""Exact arithmetic supplement for the lower bound.

Run with Python 3.9+ and its standard library. This checks the local
inequalities only. The plan, pointwise extensions, concentration and
first-difference argument are proved in the accompanying paper.
The polygon construction and parts of its tests adapt SortForge under
MIT terms. See ../THIRD_PARTY.md.
"""

from bisect import bisect_right
from fractions import Fraction as F
from pathlib import Path
from itertools import product
from math import prod as product_of


def require(test, *why):
    if not test:
        raise ArithmeticError(why)


def polygon():
    # Candidate generation, followed by an independent exact set of checks.
    D, Z = 2**23, 2**90
    x = [0]
    for k in range(16, 1, -1):
        a = D >> k
        x.extend(range(a, 2 * a, a >> max(5, 7 - (k - 2) // 4)))
    x.append(D // 2)
    m = len(x) - 1
    x.extend(D - t for t in x[-2::-1])
    require(len(x) == 1987 and x[0] == 0 and x[-1] == D)
    require(all(i < j and D % (j - i) == 0 for i, j in zip(x, x[1:])))
    grid = [p * D for p in x]
    y = [0] * len(x)

    # During generation round down. During the proof the differences
    # of consecutive heights are divisible by D**2, so this is exact.
    def at(t):
        i = min(len(x) - 2, bisect_right(grid, t) - 1)
        return y[i] + (y[i + 1] - y[i]) * (t - grid[i]) // (grid[i + 1] - grid[i])

    for _ in range(110):
        left = [
            Z * p * (D - p) // (D * D) + (at(p * p) + at(2 * p * D - p * p)) // 2
            for p in x[: m + 1]
        ]
        y = left + left[-2::-1]
    Y = Z * D * D * 100001
    y = [t * D * D * 100000 for t in y]
    require(y[0] == y[-1] == 0 and y == y[::-1])
    require(all(x[i] + x[-1 - i] == D for i in range(len(x))))
    require(
        all(
            (y[i] - y[i - 1]) * (x[i + 1] - x[i]) >= (y[i + 1] - y[i]) * (x[i] - x[i - 1])
            for i in range(1, len(x) - 1)
        )
    )
    # In 'at', the divisions now used are exact because of the factor D^2.
    for i, p in enumerate(x[: m + 1]):
        for j in range(i, len(x) - i):
            q = x[j]
            require(
                y[i] + y[j]
                <= at(p * q)
                + at(D * (p + q) - p * q)
                + (Y // (D * D)) * (D * (p + q) - 2 * p * q),
                "pool-pool",
                i,
                j,
            )
    print("pool-pool OK, knots", len(x), flush=True)
    return D, x, y, Y


def responses():
    # Inputs to the two composite guards are the three bits (x,y,z).
    # A response specifies the upward reevaluation of any increasing bit.
    table = {}
    for row in (
        (Path(__file__).resolve().parents[1] / "cert" / "responses.txt")
        .read_text()
        .splitlines()
    ):
        tag, word, *v = row.split()
        require((int(tag), word) not in table)
        table[int(tag), word] = tuple(map(F, v))
    bits = list(product((0, 1), repeat=3))

    def below(x, y):
        return all(a <= b for a, b in zip(x, y))

    monotone = [
        w
        for w in product((0, 1), repeat=8)
        if all(
            w[i] <= w[j]
            for i, x in enumerate(bits)
            for j, y in enumerate(bits)
            if below(x, y)
        )
    ]
    require(len(monotone) == 20 and len(table) == 40)
    for tag in [0, 1]:
        p = F(132, 1000) if tag else F(868, 1000)
        pk = (F(1, 2), F(1, 2), p)
        weights = [product_of(t if b else 1 - t for b, t in zip(x, pk)) for x in bits]
        guard = [(a or b and c) if tag else (a and (b or c)) for a, b, c in bits]
        low = [i for i, x in enumerate(guard) if not x]
        high = [i for i, x in enumerate(guard) if x]
        bias = sum(weights[i] for i in high)
        require(bias == F(533 if tag else 467, 1000))
        rep = {w: table[tag, "".join(map(str, w))] for w in monotone}
        for w in monotone:
            f = rep[w]
            require(len(f) == len(low))
            for j, i in enumerate(low):
                require(w[i] <= f[j] <= 1)
                for k, l in enumerate(low):
                    if below(bits[i], bits[l]):
                        require(f[j] <= f[k])
            for v in monotone:
                if below(w, v):
                    require(below(f, rep[v]))
            lhs = sum(a * weights[i] for a, i in zip(f, low))
            rhs = sum(w[i] * weights[i] for i in high)
            require(lhs * bias == rhs * (1 - bias), w, f)
    # Two linked guards for merging into a common K.
    m = F(132, 1000)
    pr = {(x, y, z): (m if z else 1 - m) / 4 for x, y, z in bits}
    j = lambda x, y, z: x or (y and z)
    require(sum(w for (x, y, z), w in pr.items() if j(x, y, z)) == F(533, 1000))
    require(sum(w for (x, y, z), w in pr.items() if j(x, y, z) or j(y, x, z)) == F(3, 4))
    print("composite guard biases and all 40 monotone responses OK", flush=True)


def verify(D, x, y, Y):
    M = 130000 * D
    N = 3 * M * M * 10**13 * 467**2 * 533**2
    W = N * Y * 10**7
    require(N % D == 0 and N % 400 == 0 and N % 13 == 0 and W % Y == W % N == 0)
    u = W // N
    require(u % 100000 == 0)
    grid = [p * (N // D) for p in x]
    ys = [z * (W // Y) for z in y]
    slopes = []
    for i in range(len(grid) - 1):
        s, r = divmod(ys[i + 1] - ys[i], grid[i + 1] - grid[i])
        require(r == 0)
        slopes.append(s)
    require(slopes[0] <= 64 * u and N // 2 in grid)
    require(min(s for p, s in zip(grid, slopes) if 100 * p < 71 * N) >= -2 * u)

    def h(p):
        require(0 <= p <= N, p)
        i = min(len(slopes) - 1, bisect_right(grid, p) - 1)
        return ys[i] + (p - grid[i]) * slopes[i]

    def mul(p, k):
        require(p % 1000 == 0)
        return p // 1000 * k

    def scaled(p, k):
        require(p % 100000 == 0)
        return p // 100000 * k

    def prod(p, q):
        require(p * q % N == 0)
        return p * q // N

    def unit(z):
        return z * (W // 100000)

    def check(name, val):
        require(val >= 0, name, F(val, W))
        print(name, "slack x 10^9 (floor)", val * 10**9 // W, flush=True)

    # T represents the .533 promise whose next contact cannot be with a pool bit.
    # B is the price of H. W without a quote is the unit of price.
    V, B, T, R, C, K = map(unit, (142260, 192271, 192255, 189200, 258310, 333548))
    lo, hi = mul(N, 467), mul(N, 533)
    kg = mul(N, 750)
    tilt = [
        21151,
        19702,
        18560,
        17491,
        16451,
        15426,
        14406,
        13387,
        12366,
        11341,
        10312,
        9276,
        8235,
        7190,
        6136,
        5079,
        4016,
        2951,
        1883,
        813,
        0,
    ]
    tilt += [-v for v in tilt[-2::-1]]
    mesh = sorted(set(grid + [i * (N // 40) for i in range(41)]))

    def piece(row, p, scale, offset):
        i, r = divmod(scale * p, N)
        i -= offset
        require(0 <= i < len(row) and (r == 0 or i + 1 < len(row)))
        return (row[i] * N if not r else row[i] * (N - r) + row[i + 1] * r) * (u // 100000)

    def G(p):
        require((V + W + h(p)) % 2 == 0)
        return (V + W + h(p)) // 2 + piece(tilt, p, 40, 0)

    def price(g):
        table = [
            190761,
            191359,
            191453,
            191422,
            191282,
            191044,
            190718,
            190309,
            189825,
            189272,
            188652,
            187971,
            187231,
            186435,
        ]
        return piece(table, g, 100, 45)

    for p in mesh:
        require(G(p) + G(N - p) == W + V + h(p))
    q, e, m = map(lambda z: mul(N, z), (250, 375, 500))
    check("PF", R + C + hi * u - 2 * W + h(hi) - 3 * V)
    check("PP same", 2 * B + C - 2 * W + h(lo) - 4 * V)
    check("PP opposite", 5 * W // 4 + 2 * h(q) + 2 * h(e) - 4 * V)

    def pair(p):
        g = mul(N, 450) + mul(p, 130)
        w, v = mul(p, 580), p + mul(N - p, 267)
        return h(w) + h(v) + (p - 2 * w) * u + price(g) - 2 * V - h(p)

    check("P-pool", min(map(pair, grid + [i * (N // 13) for i in range(14)])))

    # Sharing a seed with an earlier wire is allowed.
    def shared_pair(p, r):
        require((p - r) % 467 == 0)
        w = mul(r, 700) + mul((p - r) // 467 * 533, 300)
        v = p + mul(hi - r, 525)
        return h(w) + h(v) + (p - 2 * w) * u + T - 2 * V - h(p)

    check(
        "P-shared",
        min(shared_pair(p, r) for p in grid + [hi] for r in (prod(hi, p), min(hi, p))),
    )
    roles = [
        ("H", 1, lo, B, 750, 256, 475),
        ("T", 1, hi, T, 767, 0, 0),
        ("R", 1, hi, R, 767, 284, 378),
        ("C", 2, hi, C, 832, 256, 558),
        ("K", 3, kg, K, 900, 270, 420),
    ]
    roles = [(a, d, g, c, mul(N, t), al, be) for a, d, g, c, t, al, be in roles]
    simplegrid = sorted(set(mesh + [t[2] for t in roles]))

    def pool(d, g, p, r, al, be):
        require(r * N % g == 0)
        off = r * N // g - p
        require(0 <= off <= N - g - p + r)
        w = r + mul(p - r, be)
        v = g + p - r + mul(off, al)
        return ((d + 1) * v + (d - 1) * w - d * p) * u + h(w) + h(v) - h(p)

    def diff_v(d, g, g2):
        return max(mul(N, 832 if d == 2 else 898), g + g2 - prod(g, g2))

    def different(d, g, d2, g2, upper):
        v = diff_v(d, g, upper)
        return ((d + 1) * v + (d2 - 1) * g2) * u + h(v) + h(g2)

    for name, d, g, c, t, al, be in roles:
        require(0 <= al <= be <= 1000 and 2 * (t - g) >= N - g and t <= N)
        tf = mul(N, 742) if d == 1 else t
        require(tf >= g + prod(e, N - g))
        check(name + "-F", ((d + 1) * tf - e) * u + h(tf) + h(e) - c - V)
        check(
            name + "-P.l", ((d + 1) * t + N - e - 2 * q) * u + h(t) + h(e) + h(q) - c - 2 * V
        )
        if d == 1:
            check(name + "-P.u", h(hi) + C + B - W - c - 2 * V)
        else:
            require(g + hi - prod(g, hi) <= t)
            check(name + "-P.u", (d + 1) * t * u - W + B + h(hi) + h(t) - c - 2 * V)
        if name != "T":
            check(
                name + "-pool",
                min(
                    pool(d, g, p, r, al, be) - c
                    for p in simplegrid
                    for r in (prod(g, p), min(p, g))
                ),
            )
        opposite = []
        same = []
        for name2, j, g2, b, t2, _, _ in roles:
            opposite.append(((d + 1) * t + (j + 1) * t2 - N) * u + h(t) + h(t2) - c - b)
            if d > j:
                same.append(different(d, g, j, g2, g2) - c - b)
            if d != j:
                continue
            # Aligned guards share a base. The two C states have a union
            # with bias <=.750. These two operations defer the high bit.
            if d == 1:
                w = max(min(g, g2), m)
                require(min(g, g2) <= w <= hi and max(g, g2) <= hi)
                same.append(C + h(w) - c - b)
                continue
            if d == 2:
                w = mul(N, 627)
                require(kg == 3 * N // 4 and g == g2 == hi and min(g, g2) <= w <= kg)
                same.append(K + h(w) + w * u - c - b)
                continue
            w0 = mul(N, 742)
            v0 = mul(N, 898)
            # Both settled. Piecewise affine with at most two bends.
            r0, r1 = prod(g, g2), min(g, g2)
            for r in [r0, r1, w0, g + g2 - v0]:
                if not r0 <= r <= r1:
                    continue
                v = max(v0, g + g2 - r)
                w = max(w0, r)
                require(r <= w <= v <= N and v >= g + g2 - r)
                same.append(h(w) + h(v) + ((d - 1) * w + (d + 1) * v) * u - c - b)
        check(name + "-opposite", min(opposite))
        check(name + "-same", min(same))

    # A high at C or K. The second promise has higher degree.
    def joint(p, z, r, d, a, b, l, j):
        require(0 <= b <= min(a, l, j) and max(a, l, j) <= 1000)
        zero = N - p - z + r
        w = r + mul(zero, b) + mul(p - r, l) + mul(z - r, j)
        v = N - zero + mul(zero, a)
        second = v - (p - r) + mul(p - r, l)
        return (2 * v + (d - 1) * second) * u + h(w) + h(v)

    for name, d, g, c, t, *_ in roles:
        if d == 1:
            continue
        pars = (430, 141, 639, 318) if d == 2 else (80, 1, 368, 272)
        check(
            "A-" + name,
            min(
                joint(p, g, r, d, *pars) - G(p) - c
                for p in simplegrid
                for r in (prod(p, g), min(p, g))
            ),
        )
    # W has guard probability x=hi+(1-hi)p and credit Q(x).
    surcharge = max(2 * V + W - B, B) - h(hi)

    def Q(t):
        require(hi <= t <= N and (t - hi) % 467 == 0)
        return G((t - hi) // 467 * 1000) + surcharge

    lifted = [hi + mul(t, 467) for t in mesh]
    require(all(Q(t) == G(p) + surcharge for t, p in zip(lifted, mesh)))
    check("W birth against P.u", surcharge + h(hi) + B - W - 2 * V)
    check("W birth against H,T,R", surcharge + h(hi) - max(B, T, R))
    # Settlement, including opposite contacts, on a common fresh coordinate.
    costs = {}
    for name, X, d, fun, prob in [("A", mesh, 1, G, 57164), ("W", lifted, 2, Q, 50000)]:
        require(prob >= 50000)
        minimum = min(
            (d + 1) * (p + scaled(N - p, prob)) * u + h(p + scaled(N - p, prob)) - fun(p)
            for p in X
        )
        costs[name] = minimum
        check(name + "-F", minimum + h(e) - e * u - V)
        check(name + "-P.l", minimum + (N - e - 2 * q) * u + h(q) + h(e) - 2 * V)
        check(name + "-opposite", 2 * minimum - W)
        for name2, j, g, c, t, *_ in roles:
            check(name + "-opposite " + name2, minimum + ((j + 1) * t - N) * u + h(t) - c)
    check("A-opposite W", sum(costs.values()) - W)

    def settle(s):
        return min(
            3 * (s + prod(N - s, p)) * u + h(s + prod(N - s, p)) - Q(p) for p in lifted
        )

    check("W-P.u", settle(hi) + h(hi) + B - W - 2 * V)
    check("W-H,T,R", settle(hi) + h(hi) - max(B, T, R))
    sc = mul(N, 600)
    require(sc >= hi)
    check("W-C", settle(sc) + h(sc) + sc * u - C)

    def same_w(p, z, r, d, a, b, l, j):
        require(0 <= b <= min(a, l, j) and max(a, l, j) <= 1000)
        zero = N - p - z + r
        w = r + mul(zero, b) + mul(p - r, l) + mul(z - r, j)
        v = N - zero + mul(zero, a)
        second = v - (p - r) + mul(p - r, l) if d >= 2 else w + (z - r) - mul(z - r, j)
        return (3 * v + w + (d - 2) * second) * u + h(w) + h(v)

    check(
        "W-K",
        min(
            same_w(p, kg, r, 3, 190, 0, 702, 0) - Q(p) - K
            for p in lifted + [kg]
            for r in (prod(p, kg), min(p, kg))
        ),
    )
    gs = [i * (N // 100) for i in range(45, 59)]
    width = 13 * (N // 400)
    require(0 <= 520 * 58 <= 410 * 100)

    def pay_pool(x, q, r, shift):
        w = r + mul(q - r, 410)
        v = x + q - r + mul(r - prod(x, q) - shift, 520)
        return (2 * v - q) * u + h(w) + h(v) - h(q)

    pts = sorted(set(grid + gs))

    def cuts():
        for a in gs:
            for p in pts:
                yield a, p
        for p in pts:
            if gs[0] <= p <= gs[-1]:
                yield p, p

    check(
        "X-pool",
        min(
            pay_pool(a, p, r, shift) - price(a)
            for a, p in cuts()
            for r in (prod(a, p), min(a, p))
            for shift in (0, width)
        ),
    )
    require(0 <= 27496 <= 41630 <= 100000 and 0 <= 3984 <= 12351 <= 100000)
    require(0 <= 17573 <= 41634 <= 47584 <= 100000)

    def apool(p, z, r):
        w = r + scaled(z - r, 41630)
        v = p + z - r + scaled(N - p - z + r, 27496)
        return (2 * v - z) * u + h(w) + h(v)

    def aa(p, z, r):
        zero = N - p - z + r
        w = r + scaled(zero, 17573) + scaled(p + z - 2 * r, 41634)
        v = N - zero + scaled(zero, 47584)
        return 2 * v * u + h(w) + h(v)

    def wpool(p, z, r):
        w = r + scaled(z - r, 12351)
        v = p + z - r + scaled(N - p - z + r, 3984)
        return (3 * v + w - 2 * z) * u + h(w) + h(v)

    def wa(p, z, r):
        return same_w(p, z, r, 1, 96, 95, 284, 236)

    def ww(p, z, r):
        return same_w(p, z, r, 2, 93, 0, 185, 185)

    for tag, fn, X, Z, left, right in [
        ("A-pool", apool, mesh, grid, G, h),
        ("A-A", aa, mesh, mesh, G, G),
        ("W-pool", wpool, lifted, grid, Q, h),
        ("W-A", wa, lifted, mesh, Q, G),
        ("W-W", ww, lifted, lifted, Q, Q),
    ]:
        l, r = list(map(left, X)), list(map(right, Z))
        worst = W
        for i, p in enumerate(X):
            for j, z in enumerate(Z):
                if X is Z and i > j:
                    continue
                gap = min(fn(p, z, prod(p, z)), fn(p, z, min(p, z))) - l[i] - r[j]
                if gap < worst:
                    worst = gap
                    require(gap >= 0, tag, p, z, gap)
        for t in sorted(set(X + Z)):
            if max(X[0], Z[0]) <= t <= min(X[-1], Z[-1]):
                worst = min(worst, fn(t, t, t) - left(t) - right(t))
        check(tag, worst)
    require(F(V, W) - F(569, 400) == F(1, 10000))
    print("OK at V =", F(V, W))


if __name__ == "__main__":
    responses()
    verify(*polygon())
