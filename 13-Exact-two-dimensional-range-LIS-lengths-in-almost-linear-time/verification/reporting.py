"""Trace an optimal chain with a separately tagged history.

This variant of Section 12 tags jumps and uses a predecessor. The proved
reporting programs tag all caps. Empty nodes are shared and expose no chain.
"""

from dataclasses import dataclass
from guide import History
from moments import WindowIndex


def cat(a, b):
    """All internal nodes have two nonempty children."""
    if a is None:
        return b
    if b is None:
        return a
    return a, b


def letters(string, reflected):
    stack = [string] if string is not None else []
    while stack:
        v = stack.pop()
        if isinstance(v, int):
            yield v
        else:
            a, b = v
            stack.extend((a, b) if reflected else (b, a))


@dataclass(eq=False, frozen=True)
class Node:
    key: int
    tag: object = None
    left: object = None
    right: object = None


NO_JUMP = object()


class Tags:
    """Mirror the profile operations. A path spells one chain."""

    def __init__(self, p, span):
        self.p, self.span, self.height = p, span, p.height
        self.zero = Node(0)
        for _ in range(self.height):
            self.zero = self.join(self.zero, self.zero)
        self.levels = {}

    def join(self, x, y):
        return Node(self.p.join(x.key, y.key), None, x, y)

    def tagged(self, v, tag):
        if not self.p.mass[v.key] or tag is None:
            return v
        return Node(v.key, cat(tag, v.tag), v.left, v.right)

    def children(self, v):
        return self.tagged(v.left, v.tag), self.tagged(v.right, v.tag)

    def insert(self, root, key, width):
        def add(v, k, w):
            if w == 1:
                assert v.key == 0 and k == 1
                return Node(1)
            x, y = self.children(v)
            h = w//2
            if k <= h:
                return self.join(add(x, k, h), y)
            return self.join(x, add(y, k-h, h))

        return self.tagged(add(root, key, width), key)

    def splice(self, u, v, lead=0):
        mass = self.p.mass
        if mass[v.key] <= lead + mass[u.key]:
            return u
        if u.left is None:
            assert v.key == 1 and not lead
            return v
        a, b = self.children(u)
        c, d = self.children(v)
        gap = lead + mass[a.key] - mass[c.key]
        if gap < 0:
            return self.join(self.splice(a, c, lead), d)
        return self.join(a, self.splice(b, d, gap))

    def prime(self, v, h):
        if not h or v in self.levels:
            return
        stop = max(0, h-self.span)
        table = self.levels[v] = []
        last = NO_JUMP

        def walk(x, d, prefix):
            nonlocal last
            if d == stop:
                table.append((x, prefix, last))
                self.prime(x, d)
                if self.p.mass[x.key]:
                    suffix = self.levels[x][-1][2] if d else x.tag
                    last = cat(prefix, suffix)
            else:
                path = cat(prefix, x.tag)
                walk(x.left, d-1, path)
                walk(x.right, d-1, path)

        walk(v, h, None)
        table.append((None, None, last))

    def read(self, v, cap):
        """Follow the cap and remember the last jump on its left."""
        if not cap:
            return None
        h, prefix, last = self.height, None, None
        while h:
            h = max(0, h-self.span)
            k, i = divmod(cap-1, 1 << h)
            cap = i+1
            v, step, other = self.levels[v][k]
            if other is not NO_JUMP:
                last = cat(prefix, other)
            prefix = cat(prefix, step)
        return cat(prefix, v.tag) if v.key else last


class Reports(WindowIndex):
    def __init__(self, word, debug=False):
        super().__init__(word, debug)
        self.where = {v: i for i, v in enumerate(word, 1)}
        self.tags = Tags(self.p, self.span)
        self.links = {}
        self.starts = {}
        for (lo, hi), (left, right) in self.history.items():
            mid = (lo+hi+1)//2
            self.mirror(left, reversed(word[lo:mid]))
            self.mirror(right, (self.n+1-v for v in word[mid:hi]))

    def mirror(self, plain, values):
        tags, h = self.tags, History(self.tags)
        self.starts[plain] = h
        for v in values:
            h.prepend(v)

        def prime(node, d):
            if node is None or id(node) in self.links:
                return
            stop = max(0, d-self.span)
            entries = self.links[id(node)] = []

            def paths(u, k, acc):
                if k == stop:
                    x = acc if k else tags.splice(h.summary(u), acc)
                    entries.append((x, u))
                    tags.prime(x, self.h)
                else:
                    l, r = (None, None) if u is None else u[1:]
                    paths(l, k-1, tags.splice(h.summary(r), acc))
                    paths(r, k-1, acc)

            paths(node, d, tags.zero)
            if d:
                prime(node[1], d-1)
                prime(node[2], d-1)

        for node in h.roots:
            prime(node, self.h)
        tags.prime(tags.zero, self.h)

    def groups(self, plain, size, floor):
        node, d = self.starts[plain].roots[size], self.h
        while node is not None:
            d = max(0, d-self.span)
            k, floor = divmod(floor, 1 << d)
            v, node = self.links[id(node)][k]
            yield v
            if not d:
                return
        yield self.tags.zero

    def report(self, q):
        l, r, a, b = q
        l, a = l-1, a-1
        k = self.from_size[r-l-1]
        border = ((l >> k)+1) << k
        if border < r:
            k = self.from_edge[border]
        start = (l >> k) << k
        end = start+(1 << k)
        mid = (start+end+1)//2
        L, R = self.history[start, end]
        best, lo, hi = 0, None, None
        for u in self.groups(L, mid-l, a):
            f = u.key
            score = self.p.prefix(f, b, self.n)
            if score > best:
                best, lo, hi = score, (u, b), None
            for v in self.groups(R, r-mid, self.n-b):
                if not self.p.mass[v.key]:
                    continue
                x, y, g = self.recovered[R, v.key]
                if self.n-y <= a:
                    continue
                score = self.p.prefix(g, self.n-a, self.n)-y
                if score > best:
                    best, lo, hi = score, None, (v, self.n-a)
                i = self.race(R, f, 0, self.n, x, g)
                score = self.price(f, 0, self.n, g, i)-self.n-y
                if score > best:
                    assert a < i+1 <= self.n-y
                    best, lo, hi = score, (u, i+1), (v, self.n-i-1)
        points = []
        if lo:
            points.extend(self.where[v] for v in letters(self.tags.read(*lo), False))
        if hi:
            points.extend(self.where[self.n+1-v] for v in letters(self.tags.read(*hi), True))
        assert len(points) == best
        assert all(l < i <= r and a < self.word[i-1] <= b for i in points)
        assert all(i < j and self.word[i-1] < self.word[j-1] for i, j in zip(points, points[1:]))
        return points

    def ask(self, q):
        points = self.report(q)
        length = super().ask(q)
        assert length == len(points)
        self.stats["output_points"] += length
        return length
