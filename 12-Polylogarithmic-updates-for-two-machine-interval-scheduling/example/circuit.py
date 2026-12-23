"""Sparse dynamic composition of integer lifts.

The upper levels of the spatial tree compose. The low low_bits levels
take minima. Unary paths with an empty sibling are contracted. A sheet
stores just its sampled outputs and a dictionary in each direction for
the cuts of the sampled rays. All snapshots share immutable nodes.
"""

from __future__ import annotations
from dataclasses import dataclass, replace

from ordered import Node, ceil, floor, first, last, get, put, items, next_key


def distinct(values):
    prev = None
    for x in sorted(values):
        if prev != x:
            yield x
        prev = x


@dataclass(frozen=True, slots=True)
class Page:
    keys: Node | None = None
    forward: Node | None = None
    reverse: Node | None = None


@dataclass(frozen=True, slots=True)
class Tree:
    low: int
    high: int
    bit: int = 0
    left: Tree | None = None
    right: Tree | None = None
    pages: tuple[Page, ...] = ()
    birth: int | None = None
    ray: tuple[int, int] = (0, 0)


def page(t, i):
    return t.pages[i] if i < len(t.pages) else BLANK


BLANK = Page()


def branch(bit, left, right, pages):
    return Tree(left.low, right.high, bit, left, right, pages)


def extend(p, t, slot):
    """Add a new identity slot while retaining all previous page views."""
    if t is None:
        return Tree(slot, slot)
    if slot == t.low or slot == t.high:
        return t
    diff = t.low ^ slot
    if diff >= 2 * t.bit:
        bit = 1 << (diff.bit_length() - 1)
        leaf = Tree(slot, slot)
        rows = t.pages
        if not t.bit and t.birth is not None:
            # A lone leaf answers directly. Expose its ray for the new branch.
            u, v = t.ray
            if v < u:
                i = t.birth
                fw, bw = cut(p, None, None, u, v)
                rows = rows[:i] + (Page(rows[i].keys, fw, bw),) + rows[i+1:]
        if slot & bit:
            return branch(bit, t, leaf, rows)
        return branch(bit, leaf, t, rows)
    if slot & t.bit:
        return branch(t.bit, t.left, extend(p, t.right, slot), t.pages)
    return branch(t.bit, extend(p, t.left, slot), t.right, t.pages)


def walk(p, t, i, x, rev=False):
    """Forward evaluation or right adjoint of all pages through i."""
    if t is None:
        return x
    if not t.bit:
        if t.birth is None or i < t.birth:
            return x
        u, v = t.ray
        if rev:
            return max(x, u + p * ((x - v) // p))
        return min(x, v - p * ((u - x) // p))
    k = x % p
    offset = x - k
    ans = x
    for s in t.pages[:i+1]:
        if rev:
            a = s.reverse
            if a:
                q = floor(a, k)
                y = q.value if q else last(a).value - p
                ans = max(ans, y + offset)
        else:
            a = s.forward
            if a:
                q = ceil(a, k)
                y = q.value if q else first(a).value + p
                ans = min(ans, y + offset)
    return ans


def cut(p, fw, bw, u, v):
    """At right endpoint u store value v, with both periodic copies."""
    x, y = u % p, v % p
    return put(fw, x, v + x - u), put(bw, y, u + y - v)


def image(p, keys, lo, hi, f, adj):
    """Distinct lifted values of f on a slice of a periodic set."""
    x = next_key(p, keys, lo)
    while x <= hi:
        y = f(x)
        yield y
        x = next_key(p, keys, adj(y) + 1)


def repair(p, old, keys, added, changed, f, adj):
    """Fix the inverse samples after a release and some new outputs.

    changed is the old tip of the deleted output and the corresponding
    interval of thresholds in the inverse map.
    """
    dirty = [adj(y) % p for y in added]
    if changed:
        u, lo, hi = changed
        dirty.append(u % p)
        dirty.extend(x % p for x in image(p, keys, lo, hi, adj, lambda x: f(x + 1) - 1))
    fw, bw = old.forward, old.reverse
    affected = list(distinct(dirty))
    for x in affected:
        y = get(fw, x)
        if y is not None:
            fw, bw = put(fw, x, None), put(bw, y % p, None)
    for x in affected:
        y = next_key(p, keys, f(x))
        if y < f(x + 1):
            fw, bw = cut(p, fw, bw, x, y)
    return Page(keys, fw, bw)


class Circuit:
    """One fixed shape and a binomial stack of historical overlays."""

    __slots__ = ("p", "split", "root", "rows")

    def __init__(self, p, low_bits=0):
        self.p = p
        self.split = 1 << low_bits
        self.root = None
        self.rows = []

    def __copy__(self):
        other = Circuit(self.p)
        other.split = self.split
        other.root = self.root
        other.rows = self.rows.copy()
        return other

    def __call__(self, x):
        return walk(self.p, self.root, len(self.rows) - 1, x)

    def adj(self, y):
        return walk(self.p, self.root, len(self.rows) - 1, y, True)

    def restricted(self, lo, hi):
        """A consecutive subproduct on a composition-only tree."""
        assert self.split == 1
        parts = []

        def collect(t):
            if not t or t.high < lo or hi < t.low:
                return
            if lo <= t.low and t.high <= hi:
                parts.append(t)
            else:
                collect(t.left)
                collect(t.right)

        collect(self.root)
        p, i = self.p, len(self.rows) - 1

        def f(x):
            for t in parts:
                x = walk(p, t, i, x)
            return x

        def adj(x):
            for t in reversed(parts):
                x = walk(p, t, i, x, True)
            return x

        return f, adj

    def fusion(self, a, b, i, cat):
        p = self.p
        if cat:
            def f(x):
                return walk(p, b, i, walk(p, a, i, x))

            def adj(y):
                return walk(p, a, i, walk(p, b, i, y, True), True)
        else:
            def f(x):
                return min(walk(p, a, i, x), walk(p, b, i, x))

            def adj(y):
                return max(walk(p, a, i, y, True), walk(p, b, i, y, True))
        return f, adj

    def clear(self, t, slot):
        """Release an occupied leaf. Return the new tree and row changes."""
        p = self.p
        rows, changes = [], []
        if not t.bit:
            u, v = t.ray
            for i in range(len(self.rows)):
                old_keys = page(t, i).keys
                added = [] if get(old_keys, v % p) else [v % p]
                rows.append(Page(put(old_keys, v % p)))
                active = t.birth is not None and i >= t.birth and u > v
                changes.append((v if active else None, added))
            return Tree(slot, slot, pages=tuple(rows)), changes

        a, b = t.left, t.right
        right = slot & t.bit
        cat = t.bit >= self.split
        child, child_log = self.clear(b if right else a, slot)
        c, d = (a, child) if right else (child, b)
        for i, (w, more) in enumerate(child_log):
            old = page(t, i)
            if right:
                candidates = more.copy()
                if cat and w is not None:
                    left_keys = page(a, i).keys
                    lo = walk(p, b, i, w - 1, True) + 1
                    hi = walk(p, b, i, w, True)
                    candidates.extend(y % p for y in image(
                        p, left_keys, lo, hi,
                        lambda x: walk(p, d, i, x),
                        lambda y: walk(p, d, i, y, True)))
            elif cat:
                candidates = [walk(p, d, i, x) % p for x in more]
                if w is not None:
                    w = walk(p, d, i, w)
            else:
                candidates = more

            keys = old.keys
            added = []
            for z in candidates:
                if get(keys, z) is None:
                    keys = put(keys, z)
                    added.append(z)

            changed = None
            if w is not None:
                tip = walk(p, t, i, w, True)
                if walk(p, t, i, tip) == w:
                    changed = (tip, w, walk(p, t, i, tip + 1) - 1)
                else:
                    w = None
            f, adj = self.fusion(c, d, i, cat)
            rows.append(repair(p, old, keys, added, changed, f, adj))
            changes.append((w, added))
        return branch(t.bit, c, d, tuple(rows)), changes

    def rebuild(self, t, slot, ray, i):
        """Merge the top rows and the new assignment. Skip empty regions."""
        here = t.low <= slot <= t.high
        if not here and len(t.pages) <= i:
            return t
        p = self.p
        rows = t.pages[:i]
        if not t.bit:
            keys = None
            for row in t.pages[i:]:
                for x, _ in items(row.keys):
                    keys = put(keys, x)
            if here:
                keys = put(keys, ray[1] % p)
            birth = i if here else t.birth
            if birth is not None:
                birth = min(i, birth)
            return replace(t, birth=birth, ray=ray if here else t.ray,
                           pages=rows + (Page(keys),))

        a = self.rebuild(t.left, slot, ray, i)
        b = self.rebuild(t.right, slot, ray, i)
        cat = t.bit >= self.split
        f, adj = self.fusion(a, b, i, cat)
        keys = page(b, i).keys
        for k, _ in items(page(a, i).keys):
            keys = put(keys, (walk(p, b, i, k) % p) if cat else k)
        fw = bw = None
        for y, _ in items(keys):
            x = adj(y)
            old = get(fw, x % p)
            if old is not None:
                if old <= y - x + x % p:
                    continue
                bw = put(bw, old % p, None)
            fw, bw = cut(p, fw, bw, x, y)
        return branch(t.bit, a, b, rows + (Page(keys, fw, bw),))

    def write(self, slot, u=0, v=0):
        """Assign the ray (endpoint u, value v), or clear with defaults."""
        assert slot >= 0
        t = extend(self.p, self.root, slot)
        t, _ = self.clear(t, slot)
        rank = 0
        while self.rows and self.rows[-1] == rank:
            self.rows.pop()
            rank += 1
        self.root = self.rebuild(t, slot, (u, v), len(self.rows))
        self.rows.append(rank)
