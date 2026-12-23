"""Reduced-scale checks of the actual large-branch bodies exported by Lean.

This file is independent of the proof. The real height rule never selects
these parameters. Special tests use a wider word, a sparse address space for
tables and a conventional Walsh circuit in place of circuit search.
"""
import itertools
import operator
import random
import sys

from check_vector import brute


def require(ok, *details):
    if not ok:
        raise AssertionError(details)


# Parse the prefix syntax into functions. Every command returns its trace cost.
class Parser:
    def __init__(self, line, jobs=None):
        self.jobs = jobs or {}
        self.tokens = iter(line.split())
        self.name = next(self.tokens)
        self.run = self.code()
        require(next(self.tokens, None) is None)

    def number(self):
        i = int(next(self.tokens))
        require(i >= 0)
        return i

    def expr(self):
        op = next(self.tokens)
        if op == "lit":
            x = self.number()
            return lambda m: m.word(x), 1
        if op == "reg":
            i = self.number()
            return lambda m: m.word(m.r[i]), 1
        if op == "load":
            b = self.number()
            addr, t = self.expr()
            return lambda m: m.read(b, addr(m)), 1 + t
        f, t = self.expr()
        g, u = self.expr()
        binary = {
            "+": operator.add, "-": lambda x, y: max(0, x - y), "*": operator.mul,
            "/": operator.floordiv, "%": operator.mod, "L": operator.lshift,
            "R": operator.rshift,
            "<": lambda x, y: int(x < y)
        }[op]

        def apply(m):
            x, y = f(m), g(m)
            if op in ("L", "R"):
                require(y < m.width)
            return m.word(binary(x, y))  # Division by zero raises an exception.
        return apply, t + u + 1

    def code(self):
        op = next(self.tokens)
        if op in self.jobs:
            return self.jobs[op]
        if op == "skip":
            return lambda m: 1
        if op == "seq":
            p, q = self.code(), self.code()
            return lambda m: p(m) + q(m) + 1
        if op == "store":
            b = self.number()
            addr, t = self.expr()
            val, u = self.expr()

            def store(m):
                m.write(b, addr(m), val(m))
                return t + u + 1
            return store
        if op == "branch":
            test, t = self.expr()
            p, q = self.code(), self.code()
            return lambda m: (p(m) if test(m) else q(m)) + t + 1
        require(op in ("bind", "repeat"))
        i = self.number()
        f, t = self.expr()
        p = self.code()

        def scoped(m):
            save = m.r[i]
            n = f(m)
            if op == "bind":
                m.r[i] = n
                v = p(m) + t + 1
            else:
                v = t + 2 + 2*n
                for j in range(n):
                    m.r[i] = j
                    v += p(m)
            m.r[i] = save
            return v
        return scoped


def pack(xs, d):
    v = 0
    for x in reversed(list(xs)):
        require(0 <= x < (1 << d))
        v = (v << d) | x
    return v


def unpack(x, d, n):
    mask = (1 << d) - 1
    return [(x >> (d*i)) & mask for i in range(n)]


def direct(xs):
    return sum(x > y for j, x in enumerate(xs) for y in xs[j+1:])


def butterfly(h, p, d, tw):
    """Each row of coefficients defines a two-input linear gate."""
    s = 1 << h
    wires = list(range(1, s + 1))
    gates = []
    for i in range(h):
        step = 1 << i
        out = []
        for j in range(s):
            gates.append((wires[j & ~step], wires[j | step], 1, p-1 if j & step else 1))
            out.append(s + len(gates))
        wires = out
    return len(gates), pack((pack(c, d) for c in [*zip(*gates), wires]), tw)


class Machine:
    def __init__(self, programs, h, ell):
        self.code = programs
        self.h, self.ell = h, ell
        self.s = s = 1 << h
        self.B, self.M = s**2, s**3
        self.a, self.L, self.W = h*ell, s*h*ell, self.M*h*ell
        self.p = p = next(x for x in range(s+1, 2*s+1) if all(x % i for i in range(2, x)))
        self.inv = pow(s, -1, p)
        d = 8*h
        tw = d*(s+1+3*h*s)
        self.D = max(5*tw+1, 3*self.W+1)
        self.width = 4*self.D+8
        self.cells = 16*self.M
        self.r = [0]*600
        self.r[4:8] = [self.D, 1 << self.D, h, ell]
        self.mem = [{} for _ in range(32)]
        self.checking = False
        self.g, tape = butterfly(h, p, d, tw)
        params = [p, self.inv, self.g, tape, s, self.B, self.M,
                  self.a, self.L, self.W, 1 << self.L, 1 << d, tw, d]
        for i, x in enumerate(params, 8):
            if i in (10, 11):
                self.r[i] = x
            else:
                programs['slot'+str(i)](self)
                self.r[i] = self.read(31, 0)
                require(self.r[i] == x, h, ell, i, self.r[i], x)
        self.audited = [0]*32

    def word(self, x):
        require(x >= 0 and x.bit_length() <= self.width)
        return x

    def address(self, b, i):
        require(0 <= b < 32)
        if 10 <= b <= 23:
            require(i.bit_length() <= 4*self.D)
        else:
            require(0 <= i < self.cells, b, i, self.cells)

    def write(self, b, i, v):
        self.address(b, i)
        require(b != 0 and (b < 10 or self.checking or b == 31))
        self.mem[b][i] = self.word(v)

    def read(self, b, i):
        self.address(b, i)
        if 10 <= b <= 23 and i not in self.mem[b]:
            require(not self.checking)
            val = self.entry(b, *unpack(i, self.D, 4))
            # Execute the original table generation commands on distinct
            # probes. The local inversion and stable sort tables are quadratic.
            if self.h <= 2 and self.audited[b] < (4 if self.h == 1 else 2):
                self.checking = True
                save = self.r[12]
                self.r[12] = i
                self.code['bank'+str(b)](self)
                self.r[12] = save
                self.checking = False
                require(self.mem[b][i] == val, self.h, b, 'table entry mismatch')
                self.audited[b] += 1
            self.mem[b][i] = self.word(val)
        return self.word(self.mem[b].get(i, 0))

    def entry(self, b, x, y, z, w):
        h, s, B, M, a, L, p = self.h, self.s, self.B, self.M, self.a, self.L, self.p
        lanes = M*self.ell
        if b == 10:
            pairs = zip(unpack(z, 2*h, lanes), unpack(w, 2*h, lanes))
            return pack(((x*u+y*v) % p for u, v in pairs), 2*h)
        if b == 11:
            def phase(j):
                sign = (-1)**((x & (j // (B*self.ell))).bit_count())
                return sign*self.inv
            return pack((phase(i)*u % p for i, u in enumerate(unpack(y, 2*h, lanes))), 2*h)
        if b == 12:
            cols = unpack(y, B*a, s)
            return pack((cols[i ^ x] for i in range(s)), B*a)
        if b == 13:
            return pack(unpack(x, h, lanes), 2*h)
        if b == 14:
            return pack((v % s for v in unpack(x, 2*h, lanes)), h)
        if b == 15:
            pieces = [unpack(v % x, a, s) for v in unpack(y, L, B)]
            return pack(itertools.chain.from_iterable(zip(*pieces)), a)
        if b == 16:
            cols = [unpack(v, a, B) for v in unpack(x, B*a, s)]
            return pack(itertools.chain.from_iterable(zip(*cols)), a)
        if b == 17:
            return pack((v // x % s for v in unpack(y, L, B)), h)
        if b == 22:
            require(x < s)
            cap = 1 << (3 * (L//4))
            words = unpack(y, L, B)
            tags, before = unpack(z, h, M), unpack(w, L, s)
            slot = x*B
            hist = [0]*s
            for digit in tags[:slot]:
                hist[digit] += 1
            for j, word in enumerate(words):
                t = tags[slot+j]
                carry = before[t] + sum(hist[t+1:])
                words[j] = word//cap*cap + (word+carry) % cap
                hist[t] += 1
            return pack(words, L)
        if b == 23:
            cap = 1 << (3 * (L//4))
            tags, before = unpack(y, h, M), unpack(x, L, s)
            return pack(((v+sum(t > i for t in tags)) % cap
                         for i, v in enumerate(before)), L)
        tags = unpack(x, h, M)
        if b == 18:
            data = unpack(y, a, M)
            return pack((data[i] for i in sorted(range(M), key=tags.__getitem__)), a)
        if b == 19:
            return tags.count(y)
        if b == 20:
            return sum(v < y for v in tags)
        require(b == 21 and x in (h, 3*h))
        return direct(unpack(y, x, M))

    def transpose_test(self, rng):
        block = self.B*self.a
        mat = [[rng.getrandbits(block) for _ in range(self.s)] for _ in range(self.s)]
        mat[0][1] = (1 << block) - 1
        mat[1][0] = 0
        self.mem[5] = {i: pack(row, block) for i, row in enumerate(mat)}
        t = self.code['transpose'](self)
        require(t <= 600*self.s + 400*self.g)
        for i, row in enumerate(zip(*mat)):
            require(self.mem[5][i] == pack(row, block), 'transpose', self.h, i)

    def test(self, xs, vector=False):
        n, k = len(xs), len(xs).bit_length()
        require(k > 3*self.h and sorted(xs) == list(range(n)))
        N = 1 << k
        self.cells = 16*N
        self.r[0], self.r[1], self.r[3] = n, k, N
        self.mem[:10] = [{} for _ in range(10)]
        self.mem[0] = dict(enumerate(xs))
        if vector:
            z = self.L//4
            require(z > 0)
            t = self.code['vector'](self)
            rounds = (k - 3*self.h + z - 1) // z
            stage = N // self.M * (3400*self.s + 800*self.g)
            budget = 20 + 100*N + 960*self.h*N + rounds*(
                620*N + self.L//self.h*(stage+60) + 40)
            require(t <= budget, t, budget)
            entries = brute(xs)
            require(self.read(1, 0) == sum(entries), 'vector total', n, self.h, self.ell)
            require([self.read(9, i) for i in range(N)] == entries + [0]*(N-n),
                    'vector entries', n, self.h, self.ell)
            return
        t = self.code['count'](self)
        rounds = (k - 3*self.h + self.L - 1) // self.L
        stage = N // self.M * (3000*self.s + 800*self.g)
        budget = 260*N + rounds*(180*N + self.L//self.h*(stage+60) + 40)
        require(t <= budget, t, budget)
        require(self.read(1, 0) == direct(xs), 'count', n, self.h, self.ell)


def shapes(n, rng):
    xs = list(range(n))
    yield xs
    yield xs[::-1]
    yield [i//2 if i % 2 else n-1-i//2 for i in range(n)]
    yield sorted(xs, key=lambda i: bin(i)[2:].zfill(n.bit_length())[::-1])
    yield xs[n//2:] + xs[:n//2]
    yield rng.sample(xs, n)


def main():
    require(len(sys.argv) >= 2 and sys.argv[2:] in ([], ["--exhaustive"]))
    with open(sys.argv[1], encoding='ascii') as f:
        programs = {p.name: p.run for p in map(Parser, f)}
    rng = random.Random(8675309)
    for h, ell, sizes in [
            (1, 1, [8, 9, 15, 16, 17, 31, 32, 33, 127, 129]),
            (1, 2, [19, 81, 128, 255]),
            (2, 1, [64, 65, 127, 128, 255, 256, 257, 1023]),
            (2, 2, [71, 256, 511]),
            (3, 1, [512, 777, 2048]),
            (4, 1, [4097])]:
        m = Machine(programs, h, ell)
        m.transpose_test(rng)
        count = vectors = 0
        for n in sizes:
            for xs in shapes(n, rng):
                m.test(xs)
                count += 1
                if m.L >= 4:
                    m.test(xs, vector=True)
                    vectors += 1
        if h == 1 and ell == 1 and sys.argv[2:]:
            for xs in itertools.permutations(range(8)):
                m.test(xs)
                count += 1
        if h == 1 and ell == 2 and sys.argv[2:]:
            for xs in itertools.permutations(range(8)):
                m.test(xs, vector=True)
                vectors += 1
        if h <= 2 and m.L >= 4:
            require(min(m.audited[22:24]) > 0, m.audited)
        if h <= 2:
            require(min(m.audited[10:22]) > 0, m.audited)
        print(f'Reduced h={h}, ell={ell}: transpose, {count} counts, {vectors} vectors, '
              f'{sum(m.audited)} compiled table probes checked.', flush=True)


if __name__ == '__main__':
    main()
