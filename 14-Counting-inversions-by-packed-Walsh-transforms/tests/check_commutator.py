"""Independent finite-field tests of the auxiliary-coordinate pencil."""
from itertools import product
from math import comb
from random import Random

P = 97
NORM = pow(14, -1, P)
assert (14**2 - 2) % P == 0
rng = Random(12941)


def bits(n):
    while n:
        a = n & -n
        yield a
        n -= a


def dot(x, y):
    return (x & y).bit_count() % 2


def H(data, mask):
    out = data.copy()
    for k in bits(mask):
        for base in range(0, len(data), 2*k):
            for i in range(base, base+k):
                u, v = out[i], out[i+k]
                out[i] = (u + v) * NORM % P
                out[i+k] = (u - v) * NORM % P
    return out


def B(data, mask):
    out = [0] * len(data)
    for i in bits(mask):
        accumulate(out, H(data, i), 1)
    return out


def accumulate(out, row, weight):
    for i, x in enumerate(row):
        out[i] = (out[i] + weight * x) % P


def reflect(data, z):
    return [data[i ^ (z * dot(z, i))] for i in range(len(data))]


def shear(data, a, u):
    assert dot(a, a) == dot(a, u) == dot(u, u) == 0
    return [data[i ^ (u * dot(i, a)) ^ (a * dot(i, u))] for i in range(len(data))]


def swap(data, j, x):
    assert j & x == 0 and dot(x, x) == j.bit_count() == 1
    return reflect(data, j ^ x)


def direction(data, x):
    i = (~x) & (x+1)
    return reflect(H(reflect(data, i ^ x), i), i ^ x)


def cycle(data, j, x, y):
    return swap(swap(data, j, x), j, y)


def polynomial(l):
    coeff = [0] * (2*l+1)
    for a in range(-l, l+1):
        den = 1
        t = [1]
        for b in range(-l, l+1):
            if a != b:
                den = den * (2*a - 2*b) % P
                t = [(x-2*b*y) % P for x, y in zip([0]+t, t+[0])]
        accumulate(coeff, t, pow(den, -1, P) * (-1)**(a % 2))
    return coeff


def conjugated(data, C, K, l):
    # Direct expansion of f(ad_B), with no call to H on all of C here.
    coeff = polynomial(l)
    out = [0] * len(data)
    x = data
    for b in range(2*l+1):
        y = K(x)
        for a in range(2*l+1-b):
            accumulate(out, y, (-1)**b * comb(a+b, a) * coeff[a+b])
            if a+b != 2*l:
                y = B(y, C)
        if b != 2*l:
            x = B(x, C)
    return out


def edge(data, j, v, w, C, spare, l):
    u = v & w
    a = C ^ (spare * dot(C, C))
    x, y = v ^ u, w
    assert (C & x == x) and (C & y == 0)
    def K(t):
        return cycle(direction(t, x), j, x, y)
    t = shear(data, a, u)
    got = conjugated(t, C, K, l)
    assert got == H(K(H(t, C)), C)
    got = shear(got, a, u)
    assert got == cycle(H(data, j), j, v, w)
    return got


def tests():
    # Even intersections, red nonparticipants, and changes of the spare bit.
    count = 0
    for l in (1, 3, 5):
        for common in range(0, l, 2):
            v = (1 << l)-1
            w = ((1 << common)-1) | (((1 << (l-common))-1) << l)
            j = 1 << (2*l-common)
            spare = 2*j
            for red in (False, True):
                C = (v ^ (w & v)) + (4*j if red else 0)
                data = [rng.randrange(P) for _ in range((8 if red else 4)*j)]
                edge(data, j, v, w, C, spare, l)
                count += 1
    print("Exact signed commutator checks passed on", count, "edges")


def joint():
    l, q = 3, 2
    directions = [sum(1 << (q*i+a) for i, a in enumerate(v)) for v in product(range(q), repeat=l)]
    aux = (1 << (l*q+1))-1
    spare = 1 << (l*q)
    n = (aux+1)*4
    start = {v: [rng.randrange(P) for _ in range(n)] for v in directions}
    copies = [start, {v: H(x, aux) for v, x in start.items()}]
    for _ in range(2):
        weights = [rng.randrange(P) for _ in (0, 1)]
        new = []
        for t in (0, 1):
            out = {}
            for w in directions:
                total, expected = [0]*n, [0]*n
                for j, weight in zip([aux+1, 2*(aux+1)], weights):
                    accumulate(expected, H(copies[t][w], j), weight)
                    compressed = [0]*n
                    for v in directions:
                        h = (v & w).bit_count()
                        coeff = (h-1)*pow(2, -1, P) % P
                        accumulate(compressed, swap(copies[1-t][v], j, v), coeff)
                        if w != v and coeff != 0:
                            C = v & ~w
                            correction = edge(copies[t][v], j, v, w, C, spare, l)
                            accumulate(total, correction, -weight*coeff)
                    accumulate(total, swap(H(compressed, j|aux), j, w), weight)
                assert total == expected
                out[w] = total
            new.append(out)
        assert all(H(new[0][v], aux) == new[1][v] for v in directions)
        copies = new
    print("Two stages, two views, eight labels and two weighted axes passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    tests()
    joint()
