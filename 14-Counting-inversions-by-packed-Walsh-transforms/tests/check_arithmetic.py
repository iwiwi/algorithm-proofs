"""Test the division-free startup code and the two expanded RAM expressions."""
import operator
import random
import sys

from check_fast import Parser, require
from check_words import Words


class Wide(Words):
    def __init__(self, n, prepare):
        k = max(1, n.bit_length())
        self.bits = 16*(k+1)
        self.width = 8*self.bits
        self.base = 16 << k
        self.cells = 3*self.base
        self.mem = [{} for _ in range(32)]
        self.r = [n] + [0]*9
        steps = prepare(self)
        require(steps <= 3500 << k and self.read(10, 0) == k)
        for i in range(self.base+1):
            require(self.read(28, self.base+i) == i.bit_length())
            require(self.read(29, self.base+i) == self.base**2 // (self.base+i))


class Expressions:
    """Share equal subexpressions for test speed only. Reads are side-effect free."""
    binary = {"+": operator.add, "-": lambda x, y: max(0, x-y),
              "*": operator.mul,
              "<": lambda x, y: int(x < y), "L": operator.lshift, "R": operator.rshift}

    def __init__(self, lines):
        seen = {}
        self.nodes = []
        self.output = {}

        def parse(it):
            op = next(it)
            if op in ('lit', 'reg'):
                key = op, int(next(it)), None
            elif op == 'load':
                key = op, int(next(it)), parse(it)
            else:
                require(op in self.binary, 'prohibited operation', op)
                key = op, parse(it), parse(it)
            if key not in seen:
                seen[key] = len(self.nodes)
                self.nodes.append(key)
            return seen[key]

        for line in lines:
            it = iter(line.split())
            name = next(it)
            self.output[name] = parse(it)
            require(next(it, None) is None)

    def evaluate(self, m, x, y):
        m.r[1], m.r[2] = x, y
        vals = []
        for op, a, b in self.nodes:
            if op == 'lit':
                z = a
            elif op == 'reg':
                z = m.r[a]
            elif op == 'load':
                z = m.read(a, vals[b])
            else:
                if op in ('L', 'R'):
                    require(vals[b] < m.width)
                z = self.binary[op](vals[a], vals[b])
            vals.append(m.word(z))
        return vals

    def test(self, m, x, y):
        vals = self.evaluate(m, x, y)
        q = vals[self.output['divide']]
        r = vals[self.output['remain']]
        require((q, r) == divmod(x, y), x, y, q, r)


def main():
    with open(sys.argv[1], encoding='ascii') as f:
        line = next(f)
        require(not {'/', '%'}.intersection(line.split()))
        prepare = Parser(line)
        expr = Expressions(f)
    rng = random.Random(41592653)
    total = 0
    for n in (0, 1, 2, 4, 8, 16, 64, 127, 256, 1024, 4095):
        m = Wide(n, prepare.run)
        cap = 1 << m.bits
        for j in range(m.bits):
            for y in ((1 << j)-1, 1 << j, (1 << j)+1, rng.randrange(1, cap)):
                if not 0 < y < cap:
                    continue
                q = (cap-1)//y
                for x in (0, y-1, y, cap-1, q*y, q*y-1, rng.randrange(cap)):
                    expr.test(m, x, y)
                    total += 1
    print(f'Checked both generated tables and {total} quotient/remainder pairs.')


if __name__ == '__main__':
    main()
