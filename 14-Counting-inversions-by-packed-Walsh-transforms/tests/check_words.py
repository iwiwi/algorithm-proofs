"""Run the whole word-key program on keys spanning the actual word width."""

import itertools
import math
import random
import sys

from check_fast import Parser, direct, require
from check_vector import brute


class Words:
    def __init__(self, run, xs, vector=False):
        n = len(xs)
        k = max(1, n.bit_length())
        self.width = 16*(k+1)
        self.cells = 16 << k
        self.mem = [{} for _ in range(32)]
        self.mem[0] = dict(enumerate(xs))
        self.r = [n] + [0]*599
        t = run(self)
        packet = math.isqrt(k+3)-1
        if vector:
            require(t <= (3200+700*k) << k, t, n)
            require([self.read(9, i) for i in range(n)] == brute(xs))
        else:
            require(t <= (3200+4400*packet) << k, t, n)
        require(self.read(1, 0) == direct(xs), xs)
        for rank, i in enumerate(sorted(range(n), key=xs.__getitem__)):
            require(self.read(0, i) == rank)

    def word(self, x):
        require(x >= 0 and x.bit_length() <= self.width)
        return x

    def read(self, b, i):
        require(0 <= b < 32 and 0 <= i < self.cells)
        return self.word(self.mem[b].get(i, 0))

    def write(self, b, i, x):
        require(0 <= b < 32 and 0 <= i < self.cells)
        self.mem[b][i] = self.word(x)


def main():
    require(len(sys.argv) >= 2 and sys.argv[2:] in ([], ['--exhaustive']))
    with open(sys.argv[1], encoding='ascii') as f:
        p, q = map(Parser, f)
    require(p.name == 'words' and q.name == 'entries')
    rng = random.Random(27182818)
    total = 0
    for n in range(7 if sys.argv[2:] else 5):
        w = 16*(max(1, n.bit_length())+1)
        for xs in itertools.product((0, 1, 1 << (w-1), (1 << w)-1), repeat=n):
            Words(p.run, xs)
            Words(q.run, xs, vector=True)
            total += 1
    for n in (5, 7, 8, 15, 16, 17, 31, 32, 33, 127, 128, 129, 257):
        k = n.bit_length()
        w = 16*(k+1)
        hi = (1 << w)-1
        for xs in ([hi]*n, [0]*n, [hi-i for i in range(n)],
                   [1 << (i % w) for i in range(n)],
                   [hi - (1 << (i % w)) for i in range(n)],
                   [rng.getrandbits(w) for _ in range(n)],
                   [rng.choice([0, hi, hi//2, (1 << (k+1))-1, 1 << (k+1)]) for _ in range(n)]):
            Words(p.run, xs)
            Words(q.run, xs, vector=True)
            total += 1
    print(f'Both word-key programs passed {total} cases with stable ranks and direct counts.')


if __name__ == '__main__':
    main()
