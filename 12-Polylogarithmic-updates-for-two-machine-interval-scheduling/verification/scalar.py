"""Reference checks for the general binary scalar engine.

The tests compare sparse temporal pages and the specified deletion repair
against independently recomputed dense circuits, including every subtree.
"""

from itertools import product
from random import Random

from reference import Lift, ray_map


def samples(p, keys, f):
    """Least lifted preimage at each attained residue."""
    found = {}
    for x in keys:
        y = f(x)
        z = y % p
        val = x + z - y
        found[z] = min(val, found.get(z, val))
    return found


def ceiling(p, keys, x):
    return x + min(((y - x) % p for y in keys), default=p)


def repair(p, a, b, f, g, old, new, w):
    """Enumerate only new images on the single old plateau and new inputs."""
    assert a <= b
    assert all(f(x) == g(x) or f(x) % p == w % p for x in range(p))
    assert old == samples(p, a, f)
    assert new == samples(p, b, g)
    left, right = f.adj(w - 1) + 1, f.adj(w)
    probe = ceiling(p, b, left)
    changed = set()
    while probe <= right:
        val = g(probe)
        assert val not in changed
        changed.add(val)
        probe = ceiling(p, b, g.adj(val) + 1)
    expected = {g(x) for x in range(left, right + 1) if x % p in b}
    assert changed == expected
    assert len(changed) <= len(new.keys() - old.keys()) + 4
    assert len(old.keys() - new.keys()) <= 1
    updates = {z % p for z in changed} | {g(x) % p for x in b - a} | {w % p}
    page = old.copy()
    for y in updates:
        x = ceiling(p, b, g.adj(y - 1) + 1)
        if x <= g.adj(y):
            page[y] = x
        else:
            page.pop(y, None)
    assert page == new


class Node:
    def __init__(self, p, shape, grid, seeds, base):
        self.p = p
        self.shape = shape
        self.children = []
        self.score = self.coins = 0
        if not shape:
            u, v = grid[0]
            self.map = ray_map(p, {u: v})
            self.keys = seeds[0].copy()
        else:
            n = len(grid) // 2
            for i in (0, 1):
                seg = slice(i * n, (i+1) * n)
                self.children.append(Node(p, shape[1:], grid[seg], seeds[seg],
                                          base.children[i] if base else None))
            a, b = self.children
            if shape[0]:
                self.map = b.map.after(a.map)
                self.transmit = b.map
            else:
                self.map = Lift(map(min, a.map.values, b.map.values))
                self.transmit = Lift(range(p))
            self.left = samples(p, a.keys, self.transmit)
            self.keys = b.keys | self.left.keys()
            self.score += len(a.keys) + len(b.keys) + len(self.left)
            self.coins += a.coins + b.coins
        self.inverse = Lift(self.map.adj(x) for x in range(p))
        self.page = samples(p, self.keys, self.inverse)
        self.score += len(self.keys) + len(self.page)
        self.coins += self.score
        for x in range(p):
            y = base.map(x) if base else x
            assert self.map(x) <= y
            assert y == self.map(x) or self.map(x) % p in self.keys
            assert self.overlay(x, y) == self.map(x)

    def overlay(self, x, prev):
        z = ceiling(self.p, self.page, x)
        if z == x + self.p:
            return prev
        return min(prev, self.page[z % self.p] + z - z % self.p)

    def erase_check(self, new, addr, v):
        """Check both directions of image transmission along the path."""
        p = self.p
        w = v
        if self.children:
            size = 1 << (len(self.shape) - 1)
            k, i = divmod(addr, size)
            w = self.children[k].erase_check(new.children[k], i, v)
            a, b = self.children
            c, d = new.children
            if not k:
                w = self.transmit(w)
            repair(p, a.keys, c.keys, self.transmit, new.transmit,
                   self.left, new.left, w)
            assert b.keys <= d.keys
        assert self.keys <= new.keys
        for x in range(p):
            assert self.map(x) <= new.map(x)
            assert self.map(x) == new.map(x) or self.map(x) % p == w % p
        repair(p, self.keys, new.keys, self.inverse, new.inverse,
               self.page, new.page, self.inverse(w))
        assert self.score + 1 <= new.score + 12
        return w


class Frame:
    def __init__(self, rank, quota, grid, seeds):
        self.rank = rank
        self.quota = quota
        self.grid = grid
        self.seeds = seeds
        self.tree = None

    def rebuild(self, p, shape, base):
        self.tree = Node(p, shape, self.grid, self.seeds, base)
        mass = sum(map(len, self.seeds))
        assert mass <= self.quota
        assert self.tree.coins <= 4 * (len(shape) + 1) * mass

    def merge(self, older):
        self.rank += 1
        self.quota += older.quota
        self.seeds = [a | b for a, b in zip(self.seeds, older.seeds)]


class Engine:
    def __init__(self, p, shape):
        self.p, self.shape = p, shape
        self.grid = [(0, 0)] * (1 << len(shape))
        self.bins = []
        self.tally = self.count = 0

    def write(self, addr, ray):
        p = self.p
        old = self.grid[addr][1]
        below = None
        for row in self.bins:
            assert row.grid[addr] in ((0, 0), self.grid[addr])
            prev = row.tree
            row.grid[addr] = (0, 0)
            row.seeds[addr].add(old % p)
            row.quota += 1
            row.rebuild(p, self.shape, below)
            prev.erase_check(row.tree, addr, old)
            below = row.tree
        self.grid[addr] = ray
        seeds = [set() for _ in self.grid]
        seeds[addr].add(ray[1] % p)
        top = Frame(0, 1, self.grid.copy(), seeds)
        while self.bins and self.bins[-1].rank == top.rank:
            top.merge(self.bins.pop())
        top.rebuild(p, self.shape, self.bins[-1].tree if self.bins else None)
        self.bins.append(top)
        self.count += 1
        size = self.count.bit_length() + 1
        levels = len(self.shape) + 1
        assert all(a.rank > b.rank for a, b in zip(self.bins, self.bins[1:]))
        assert sum(1 << row.rank for row in self.bins) == self.count
        assert sum(row.quota for row in self.bins) <= self.count * (size + 1)
        credit = sum(20 * levels * (row.rank + 1) * row.quota + row.tree.coins
                     for row in self.bins)
        assert self.tally < self.count + credit
        self.tally = self.count + credit
        assert self.tally <= (1 + 24 * levels * size * (size + 1)) * self.count
        for x in range(-p, 2*p):
            val = x
            for row in self.bins:
                val = row.tree.overlay(x, val)
            assert val == top.tree.map(x)


def verify():
    rng = Random(18618)
    writes = 0
    for p in (1, 2, 7, 11):
        for shape in product((False, True), repeat=3):
            engine = Engine(p, shape)
            for j in range(80):
                i = rng.randrange(8) if j < 64 else 3
                u = rng.randrange(p)
                ray = (u, u - rng.randrange(1, p*4 + 1))
                engine.write(i, ray if j % 3 else (0, 0))
                writes += 1
    print(f"Scalar pages passed for {writes} overwrites with mixed composition and minimum")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please enable Python assertions.")
    verify()
