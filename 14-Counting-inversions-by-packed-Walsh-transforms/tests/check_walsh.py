"""Independent finite examples for the quantitative Walsh construction.

This is a test of the algebra, not evidence for the asymptotic cost bound.
"""
from itertools import product
from math import prod
import random

P = 1009
INV2 = pow(2, -1, P)
rng = random.Random(148)


def parity(x):
    return x.bit_count() & 1


def sign(x):
    return 1 - 2 * (x & 1)


def walsh(a, mask):
    a = a.copy()
    while mask:
        b = mask & -mask
        mask -= b
        for t, x in enumerate(a):
            if t & b:
                continue
            y = a[t ^ b]
            a[t] = (x + y) % P
            a[t ^ b] = (x - y) % P
    return a


def direct(a, mask):
    return [sum(sign(parity(i & j & mask)) * y for j, y in enumerate(a)
                if (i ^ j) & ~mask == 0) % P for i in range(len(a))]


def spectral():
    for half in (1, 2, 3):
        s = 1 << half
        x = [rng.randrange(P) for _ in range(s * s)]
        def conv(a):
            return walsh([a[i ^ ((i % s) * s)] for i in range(s*s)], s-1)
        y = walsh(x, s*s-1)
        z = conv(x)
        assert conv(y) == [(s * sign(parity(u & v)) * z[v*s+u]) % P
                            for u in range(s) for v in range(s)]
        assert y == direct(x, s*s-1)
    print("Signed swap identity checked on 2, 4 and 6 bits.")


def label(k, q, v):
    return sum(1 << (1 + i*q + b) for i, b in enumerate(v))


def weighted(v, w):
    d = sum(a != b for a, b in zip(v, w))
    return prod((1-d*pow(2*i, -1, P)) % P
                for i in range(1, len(v)//2+1)) % P


def coeffs(k):
    def f(t):
        return prod((1-(k-t)*pow(2*i, -1, P)) % P
                    for i in range(1, k//2+1)) % P
    v = [f(t) for t in range(k+1)]
    out = []
    while v:
        out.append(v[0])
        v = [(b-a) % P for a, b in zip(v, v[1:])]
    assert all(c == 0 for c in out[k//2+1:])
    return out


def charged(labels, common, k, D):
    cs = coeffs(k)
    res = {v: [0]*(1 << D) for v in labels}
    for I in range(1 << k):
        weight = cs[I.bit_count()]
        if weight == 0:
            continue
        groups = {}
        for v in labels:
            groups.setdefault(tuple(x for i, x in enumerate(v) if (I >> i) & 1), []).append(v)
        for g in groups.values():
            tot = [sum(xs) % P for xs in zip(*(common[v] for v in g))]
            y = walsh(tot, (1 << D)-1)
            for w in g:
                res[w] = [(a + b*weight) % P for a, b in zip(res[w], y)]
    return res


def pencil(k=3, q=2, m=3):
    labels = list(product(range(q), repeat=k))
    D = k*q+1
    size = 1 << D
    n = 1 << (m+D-1)
    vec = {v: label(k, q, v) for v in labels}
    scale = [rng.randrange(P) for _ in range(m)]
    src = {v: [rng.randrange(P) for _ in range(n)] for v in labels}
    def polar(v, x):
        a = 1 ^ vec[v]
        return x ^ (a if parity(a & x) else 0)
    res = {v: [0]*n for v in labels}
    ref = {v: [0]*n for v in labels}
    # The y_j are distinguished bits. The D-1 auxiliary bits are below them.
    for j in range(m):
        for v in labels:
            mask = (1 << (D-1)) - 1 + (1 << (j+D-1))
            y = walsh(src[v], mask)
            ref[v] = [(a + scale[j]*b) % P for a, b in zip(ref[v], y)]
        for z in range(1 << m):
            if (z >> j) & 1:
                continue
            def pos(x):
                return ((z ^ ((x & 1) << j)) << (D-1)) + (x >> 1)
            def localpos(v, x):
                return pos(polar(v, x))
            common = {v: [src[v][localpos(v, x)] for x in range(size)] for v in labels}
            out = charged(labels, common, k, D)
            for v in labels:
                for w in labels:
                    weight = weighted(v,w)
                    if v == w or not weight:
                        continue
                    assert parity(vec[v] & vec[w]) == 0
                    # One covering rectangle per ordered pair suffices for this test.
                    u = vec[v] & vec[w]
                    a = (vec[v] ^ u) & -(vec[v] ^ u)
                    a ^= parity(a)
                    A = vec[v] ^ u
                    B = (size-1) ^ A
                    def R(t):
                        return t ^ (u if parity(t & a) else 0) ^ (a if parity(t & u) else 0)
                    RT = R
                    assert R(vec[v]) & B == RT(vec[w]) & A == 0
                    for b in (1 << i for i in range(D)):
                        assert R(R(b)) == b
                        if b & A:
                            assert polar(w, R(b)) & 1 == 0
                        else:
                            assert polar(v, RT(b)) & 1 == 0
                    # First do just the source auxiliary transform, without knowing j.
                    # This is indexed by all original addresses and reused for all j.
                    aux = {}
                    for i in range(n):
                        if i & ~((1 << (D-1))-1) != (z << (D-1)) and not (
                            i & ~((1 << (D-1))-1) == ((z ^ (1 << j)) << (D-1))):
                            continue
                        shift = RT(polar(v, (i % (size//2))*2))
                        # The distinguished bit only displaces the untransformed side.
                        key = ((i >> (D-1)), shift)
                        aux[key] = src[v][i]
                    h = {}
                    for fixed, x in aux:
                        h[fixed, x] = sum(sign(parity(x & y & B))*val
                            for (g,y),val in aux.items() if g == fixed and not (x ^ y) & A) % P
                    # Frequency coordinates require relocating the B index.
                    # Use the basis sign and the inverse shear to select the source wire.
                    expected = walsh([common[v][RT(x)] for x in range(size)], B)
                    mid = []
                    for x in range(size):
                        bit = parity(x & R(vec[v]))
                        r = RT(polar(v, bit))
                        shift = x ^ (r & A)
                        fixed = z ^ (bit << j)
                        assert not r & B
                        mid.append(h[fixed,shift])
                    assert mid == expected
                    delta = walsh(mid,A)
                    for x, y in enumerate(delta):
                        out[w][R(x)] = (out[w][R(x)] - weight*y) % P
            for v in labels:
                for x,y in enumerate(out[v]):
                    p = localpos(v,x)
                    res[v][p] = (res[v][p] + scale[j]*y) % P
    assert res == ref
    print(f"Shared pencil checked with {len(labels)} labels, {m} queries, {n} positions.")


def lagrange(knots, values, x):
    return sum(y * prod((x-b)*pow((a-b) % P,-1,P) % P for b in knots if b != a)
               for a,y in zip(knots,values)) % P


def repair():
    for m, width in [(5, 1), (7, 2), (9, 2)]:
        knots = list(range((m//2)-width, (m//2)+width+2))
        interp = [lagrange(knots, [sign(c) for c in knots], i) for i in range(m+1)]
        R = 1 << m
        for _ in range(8):
            fr = rng.randrange(R)
            z = sign(parity(fr))
            a = [sign(parity(r))*interp[(r ^ fr).bit_count()] % P for r in range(R)]
            x = [rng.randrange(P) for _ in range(R)]
            E = [r for r in range(R) if (r ^ fr).bit_count() not in knots]
            checks = [sum(pow(r,j,P) * (a[r]-z)*x[r] for r in range(R)) % P
                      for j in range(len(E))]
            # Lagrange coefficient computation, transposed on the error support.
            def coeffs_for(r):
                c = [1]
                for v in E:
                    if v != r:
                        c = [(u - v*w)*pow((r-v)%P,-1,P) % P
                             for u,w in zip([0]+c,c+[0])]
                return c
            co = [coeffs_for(r) for r in E]
            e = [sum(c*t for c,t in zip(row,checks)) % P for row in co]
            D = [-(a[r]+2*z)*v*INV2 % P for r,v in zip(E,e)]
            y = [sum(c*v for c,v in zip(col,D)) % P for col in zip(*co)]
            Y = [sum(pow(r,j,P)*v for j,v in enumerate(y)) % P for r in range(R)]
            assert all((((3*c-c**3)*INV2)*v - (c-z)*w - z*v) % P == 0
                       for c,v,w in zip(a,x,Y))
    print("Prediction and exact spectral repair checked, including multiple errors.")


if __name__ == "__main__":
    spectral()
    repair()
    pencil()
