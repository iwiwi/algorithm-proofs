"""An independent, sparse implementation of the guide construction.

Dictionaries here are for differential testing only. The theorem charges
a deterministic implementation down to its word instructions.
"""

from collections import Counter
from functools import lru_cache
from math import isqrt
from typing import NamedTuple


class Profiles:
    """Interned vectors of jumps. The two possible leaves have names 0 and 1."""

    def __init__(self, height):
        self.height = height
        self.mass = [0, 1]
        self.left = [None, None]
        self.right = [None, None]
        self.nodes = {}
        self.zeros = [0]
        self.ones = [1]
        for _ in range(height):
            self.zeros.append(self.join(self.zeros[-1], self.zeros[-1]))
            self.ones.append(self.join(self.ones[-1], self.ones[-1]))
        self.zero = self.zeros[-1]

    def join(self, u, v):
        key = (u, v)
        if key not in self.nodes:
            self.nodes[key] = len(self.mass)
            self.mass.append(self.mass[u] + self.mass[v])
            self.left.append(u)
            self.right.append(v)
        return self.nodes[key]

    def insert(self, root, key, width):
        if width == 1:
            assert root == 0 and key == 1
            return 1
        l, r, half = self.left[root], self.right[root], width // 2
        if key <= half:
            return self.join(self.insert(l, key, half), r)
        return self.join(l, self.insert(r, key - half, half))

    def fill(self, root, floor, height):
        """Replace jumps in the initial segment by ones."""
        if not floor:
            return root
        if floor == 1 << height:
            return self.ones[height]
        l, r = self.left[root], self.right[root]
        half = 1 << (height - 1)
        if floor <= half:
            return self.join(self.fill(l, floor, height-1), r)
        return self.join(self.ones[height-1], self.fill(r, floor-half, height-1))

    def splice(self, u, v, lead=0):
        """The second score wins on a suffix of caps."""
        m, l, r = self.mass, self.left, self.right
        if m[v] <= lead + m[u]:
            return u
        if l[u] is None:
            assert m[v] - lead == 1
            return 1
        gap = lead + m[l[u]] - m[l[v]]
        if gap < 0:
            return self.join(self.splice(l[u], l[v], lead), r[v])
        return self.join(l[u], self.splice(r[u], r[v], gap))

    def prefix(self, root, i, width):
        total = 0
        while 0 < i < width:
            width //= 2
            if i < width:
                root = self.left[root]
            else:
                total += self.mass[self.left[root]]
                root = self.right[root]
                i -= width
        return total + (self.mass[root] if i else 0)

    def compare(self, future, now, start, width):
        """Lexicographic comparison of the two suffixes of bits."""
        if future == now or start >= width:
            return 0
        if width == 1:
            return future-now
        half = width // 2
        return (self.compare(self.left[future], self.left[now], start, half) or
                self.compare(self.right[future], self.right[now], max(0, start-half), half))


class History:
    """Each successive root prepends one letter to the processed word."""

    def __init__(self, profiles):
        self.p = profiles
        self.width = 1 << profiles.height
        self.roots = [None]

    def summary(self, node):
        return self.p.zero if node is None else node[0]

    def gather(self, node, floor, width):
        if node is None or floor >= width:
            return self.p.zero
        if floor <= 0:
            return node[0]
        half = width // 2
        if floor >= half:
            return self.gather(node[2], floor-half, half)
        return self.p.splice(self.gather(node[1], floor, half), self.summary(node[2]))

    def replace(self, node, key, profile, width):
        if width == 1:
            return profile, None, None
        l, r = (None, None) if node is None else node[1:]
        half = width // 2
        if key <= half:
            l = self.replace(l, key, profile, half)
        else:
            r = self.replace(r, key-half, profile, half)
        return self.p.splice(self.summary(l), self.summary(r)), l, r

    def prepend(self, key):
        root = self.roots[-1]
        row = self.gather(root, key, self.width)
        updated = self.p.insert(row, key, self.width)
        self.roots.append(self.replace(root, key, updated, self.width))

    def right(self, x, y):
        raw = self.gather(self.roots[min(x, len(self.roots)-1)], y, self.width)
        return self.p.fill(raw, y, self.p.height)


def lower(lo, hi, pred):
    while lo < hi:
        m = (lo+hi)//2
        if pred(m):
            hi = m
        else:
            lo = m+1
    return lo


class Block(NamedTuple):
    first: int
    stop: int
    children: tuple | None
    witness: tuple | None
    smaller: object

    def active(self, x):
        return self.first <= x < self.stop


def wide_limit(height, star):
    cap = ((height+1).bit_length()+1).bit_length()
    if star:
        count = 0
        while height > 3:
            height = (height+1).bit_length()
            count += 1
        cap = min(cap, max(4, (count+1).bit_length()//5))
    return cap


def tuning(height, mode):
    if mode == "batch":
        m = isqrt(2*height)+1
    elif mode == "middle":
        m = isqrt(height)+1
    elif mode == "quick":
        m = (height+1).bit_length()
    elif mode in ("wide", "star"):
        m = wide_limit(height, mode == "star")
    else:
        raise ValueError(mode)
    k = height//m + m//2 + 1
    return k, k//2 + 1 if mode in ("wide", "star") else 1


class Index:
    def __init__(self, word, mode="batch", debug=False):
        self.h = (len(word)+1).bit_length()
        k, self.span = tuning(self.h, mode)
        self.stride = [0] + [t for t in range(k, 0, -1) for _ in range(t)]
        assert len(self.stride) > self.h
        self.p = Profiles(self.h)
        self.n = 1 << self.h
        self.stats = Counter()
        self.word = word
        self.history = {}
        self.tables = {}
        self.debug = debug
        self.cut(0, self.n)
        self.stats["tables"] = len(self.tables)

    def cut(self, lo, hi):
        if lo >= len(self.word):
            return
        mid = (lo+hi+1)//2
        L, R = History(self.p), History(self.p)
        self.history[lo, hi] = L, R
        for elt in self.word[mid:hi]:
            R.prepend(self.n+1-elt)
        seen = set()

        def fan(node, steps, acc):
            if node is None or (not steps and node[1:] != (None, None)):
                self.build(R, acc, 0, self.n)
            elif node[1:] == (None, None):
                self.build(R, self.p.splice(node[0], acc), 0, self.n)
            else:
                fan(node[1], steps-1, self.p.splice(L.summary(node[2]), acc))
                fan(node[2], steps-1, acc)

        def force(node):
            if node is None or id(node) in seen:
                return
            seen.add(id(node))
            fan(node, self.span, self.p.zero)
            force(node[1])
            force(node[2])

        for elt in reversed(self.word[lo:mid]):
            L.prepend(elt)
            force(L.roots[-1])
        if hi-lo > 1:
            self.cut(lo, mid)
            self.cut(mid, hi)

    def price(self, f, s, w, g, i):
        p, n = self.p, self.n
        left = p.prefix(f, i-s+1, w)
        jump = p.prefix(f, i-s, w) < left
        return left + n*jump + p.prefix(g, n-1-i, n)

    def lookup(self, solver, x, g, value):
        if type(solver) is int:
            return solver
        backup, node = solver
        while node.children:
            left, right = node.children
            if not left.active(x):
                node = right
                continue
            edge = left
            while edge.children:
                a, b = edge.children
                edge = b if b.active(x) else a
            assert edge.active(x)
            i, future = edge.witness
            if self.p.compare(future, g, self.n-1-i, self.n) < 0:
                node = left
            else:
                node, backup = right, edge.smaller
        lo = self.lookup(backup, x, g, value)
        hi = self.lookup(node.smaller, x, g, value)
        assert lo <= hi
        return lo if value(lo) >= value(hi) else hi

    def build(self, R, f, s, w):
        p = self.p
        if w == 1 or p.mass[f] == 0:
            return s, None
        key = R, f, s, w
        if key in self.tables:
            return self.tables[key]
        u = self.build(R, p.left[f], s, w//2)
        v = self.build(R, p.right[f], s+w//2, w//2)

        @lru_cache(None)
        def win(x, y):
            self.stats["probes"] += 1
            g = R.right(x, y)

            def price(i):
                return self.price(f, s, w, g, i)

            a = self.lookup(u[0], x, g, price)
            b = self.lookup(v[0], x, g, price)
            return a if price(a) >= price(b) else b

        def group(node, l, width, k):
            self.stats["blocks"] += 1
            r = l+width

            def col(x):
                return lower(0, self.n, lambda y: win(x, y) < r)

            a = lower(0, self.n, lambda x: win(x, self.n) < r)
            b = lower(a, self.n, lambda x: win(x, col(x)) < l)
            if self.debug:
                for x in range(self.n):
                    active = any(l <= win(x, y) < r for y in range(self.n+1))
                    assert (a <= x < b) == active
            if k and node[1]:
                y, z = node[1]
                children = (group(y, l, width//2, k-1),
                            group(z, l+width//2, width//2, k-1))
                return Block(a, b, children, None, None)
            witness = None
            if a < b:
                y = col(b-1)
                i = win(b-1, y)
                assert l <= i < r
                witness = i, R.right(b-1, y)
            return Block(a, b, None, witness, node[0])

        tree = group((None, (u, v)), s, w, self.stride[w.bit_length()-1])
        solver = s, tree
        if self.debug:
            for x in range(self.n):
                for y in range(self.n+1):
                    g = R.right(x, y)

                    def price(i):
                        return self.price(f, s, w, g, i)

                    i = self.lookup(solver, x, g, price)
                    assert i == win(x, y) == max(range(s, s+w), key=price)
        self.tables[key] = solver, (u, v)
        return self.tables[key]

    def ask(self, q):
        lo, hi, a, b = q
        lo, a = lo-1, a-1
        l, r = 0, self.n
        while True:
            z = (l+r+1)//2
            m = min(z, len(self.word))
            if lo < m <= hi:
                break
            if lo >= m:
                l = z
            else:
                r = z
        L, R = self.history[l, r]
        x, y = hi-m, self.n-b
        g = R.right(x, y)
        best = self.p.prefix(g, self.n-a, self.n)-y

        def group(f):
            if f == self.p.zero:
                return 0
            # Deliberately no lazy construction on a missing key.
            solver = self.tables[R, f, 0, self.n][0]

            def price(i):
                return self.price(f, 0, self.n, g, i)

            i = self.lookup(solver, x, g, price)
            return max(0, price(i)-self.n-y)

        node = L.roots[m-lo]
        w, t, acc = self.n, self.span, self.p.zero
        while node is not None and w > 1:
            if not t:
                best = max(best, group(acc))
                t, acc = self.span, self.p.zero
            w //= 2
            t -= 1
            if a < w:
                acc = self.p.splice(L.summary(node[2]), acc)
                node = node[1]
            else:
                node = node[2]
                a -= w
        best = max(best, group(self.p.splice(L.summary(node), acc)))
        self.stats["questions"] += 1
        self.stats["empty"] += best == 0
        return best
