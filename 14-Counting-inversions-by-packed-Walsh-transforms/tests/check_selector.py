"""Two weighted sums select a different commutator on every supported edge."""
from check_commutator import P, H, accumulate, cycle, direction, dot, shear, rng


def weighted(data, i, q, exponent):
    out = [0] * len(data)
    for a in range(q):
        accumulate(out, H(data, 1 << (q*i+a)), a**exponent)
    return out


def isolated(M, data, i, q, a, b):
    def lhs(d):
        return weighted(d, i, q, 1)
    def rhs(d):
        return weighted(d, i, q, 0)
    out = [0] * len(data)
    md = M(data)
    if a == b:
        ops = [(rhs, 1)]
    else:
        scale = pow(a-b, -1, P)
        ops = [(lhs, scale), (rhs, -b*scale)]
    for B, c in ops:
        accumulate(out, B(md), c)
        accumulate(out, M(B(data)), -c)
    return out


def check(v, w, q):
    l = len(v)
    j = 1 << (l*q)
    spare = j*2
    x = sum(1 << (q*i+a) for i, a in enumerate(v))
    y = sum(1 << (q*i+a) for i, a in enumerate(w))
    u = x & y
    assert not dot(u, u)
    red = sum(((1 << q)-1) << (q*i) for i in range(l) if v[i] != w[i])
    red |= spare * dot(red, red)
    f = lambda z: shear(z, red, u)
    data = [rng.randrange(P) for _ in range(4*j)]
    center = lambda z: cycle(direction(z, x ^ u), j, x ^ u, y ^ u)
    direct = lambda z: cycle(H(z, j), j, x, y)
    z = f(data)
    assert f(H(center(H(z, x)), x)) == direct(data)
    # Check each step, including the case of two equal letters.
    before = 0
    for i, (a, b) in enumerate(zip(v, w)):
        def M(t):
            return H(center(H(t, before)), before)
        def bracket(t):
            return isolated(M, t, i, q, a, b)
        single = 1 << (q*i+a)
        target = H(M(z), single)
        accumulate(target, M(H(z, single)), -1)
        assert bracket(z) == target
        second = isolated(bracket, z, i, q, a, b)
        got = M(z)
        accumulate(got, second, -pow(2, -1, P))
        assert got == H(M(H(z, single)), single)
        before |= single


def tests():
    count = 0
    for q in (2,3,4,5,6,7):
        for a in range(q):
            for b in range(q):
                if a != b:
                    check((a,), (b,), q)
                    count += 1
    for v, w, q in [((0,0,1), (1,1,0), 2), ((0,0,1), (0,1,1), 2),
                    ((0,1,2), (2,0,1), 3), ((0,1,0), (1,1,0), 3)]:
        check(v, w, q)
        count += 1
    print("Two sums and double commutators passed on", count, "edges")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization")
    tests()
