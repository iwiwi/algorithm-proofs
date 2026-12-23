"""Check the actual square startup and full multiplication replacement."""
from itertools import product
import random
import sys

from check_arithmetic import Expressions
from check_fast import Parser, require
from check_words import Words


class Squares(Words):
    def __init__(self, n, startup):
        k = max(1, n.bit_length())
        self.width = 128*(k+1)
        self.radix = 2 << k
        self.cells = 64 << k
        self.mem = [{} for _ in range(32)]
        self.mem[0] = {i: n-1-i for i in range(n)}
        self.r = [n] + [0]*9
        steps = startup(self)
        require(steps <= 350 << k and self.read(10, 0) == k)
        require(all(self.read(0, i) == n-1-i for i in range(n)))
        for i in range((4 << k)+1):
            require(self.read(30, (48 << k)+i) == i*i)


class Product(Expressions):
    def __init__(self, lines):
        self.root = int(next(lines))
        self.nodes = []
        sizes = []
        for j, line in enumerate(lines):
            op, a, b = line.split()
            a, b = int(a), int(b)
            require(min(a, b) >= 0)
            if op in ('lit', 'reg'):
                require(b == 0)
                size = 1
            elif op == 'load':
                require(a < 32 and b < j)
                size = 1+sizes[b]
            else:
                require(op in ('+', '-', 'L', 'R', '<') and max(a, b) < j)
                size = 1+sizes[a]+sizes[b]
            self.nodes.append((op, a, b))
            sizes.append(size)
        require(0 <= self.root < len(sizes))
        self.size = sizes[self.root]

    def test(self, machine, x, y):
        require((x*y).bit_length() <= machine.width)
        result = self.evaluate(machine, x, y)[self.root]
        require(result == x*y, x, y, result)


def main():
    with open(sys.argv[1], encoding='ascii') as file:
        line = next(file)
        require(not {'/', '%', '*', '&', '|'}.intersection(line.split()))
        startup = Parser(line)
        require(startup.name == 'startup')
        expr = Product(file)
    rng = random.Random(99771)
    total = 0
    for n in (0, 1, 2, 4, 7, 16, 63, 127, 256, 1024, 4095):
        m = Squares(n, startup.run)
        hi = (1 << m.width)-1
        half = 1 << (m.width//2)
        pairs = [(0, hi), (hi, 0), (1, hi), (hi, 1), (half-1, half+1),
                 (half, half-1), (m.radix-1, hi//(m.radix-1))]
        if n in (1, 2):
            pairs.extend(product(range(m.radix), repeat=2))
        for i in (1, m.width//4, m.width//2, m.width-1, rng.randrange(m.width)):
            x = 1 << i
            y = rng.randrange(x, min(x*2, hi+1))
            pairs.extend([(x, hi//x), (hi//y, y), (rng.randrange(hi//y+1), y)])
        for x, y in pairs:
            expr.test(m, x, y)
            total += 1
    print(f'Checked square generation and {total} full products, '
          f'{expr.size} nodes before sharing and {len(expr.nodes)} after.')


if __name__ == '__main__':
    main()
