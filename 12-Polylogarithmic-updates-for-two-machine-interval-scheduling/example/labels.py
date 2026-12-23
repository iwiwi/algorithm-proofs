"""Order maintenance by rebuilding a subtree above a full child.

A handle ticket owns a job. Each endpoint ticket also points to its job.
All comparisons on user keys go through less-than.
"""

from __future__ import annotations

from dataclasses import dataclass


def same(a, b):
    return not (a < b or b < a)


@dataclass(frozen=True, slots=True, eq=False)
class Ticket:
    job: tuple
    role: int

    def __lt__(self, other):
        # Place the handle alphabet before the time alphabet.
        i, a, b = self.job
        j, c, d = other.job
        if not self.role or not other.role:
            if self.role == other.role:
                return i < j
            return self.role < other.role
        x = b if self.role == 1 else a
        y = d if other.role == 1 else c
        if not same(x, y):
            return x < y
        if self.role != other.role:
            return self.role < other.role
        return i < j


def tickets(job):
    return [Ticket(job, r) for r in (0, 1, 2)]


def capacity(h):
    return (4 if h % 2 == 0 else 6) << (h//2)


def span(h):
    return 4 << h


def count(t):
    return t.n if t else 0


@dataclass(frozen=True, slots=True)
class Rope:
    """Every internal node has two or three children of equal rank."""
    rank: int
    peak: Ticket | None
    tray: tuple = ()
    children: tuple[Rope, ...] = ()


@dataclass(frozen=True, slots=True)
class Node:
    n: int
    first: Ticket
    rope: Rope
    tray: tuple = ()
    left: Node | None = None
    right: Node | None = None


def higher(a, b):
    """Keep a finish ticket of largest start, with None for an empty set."""
    if a is None or (b is not None and a.job[1] < b.job[1]):
        return b
    return a


def group(children):
    assert 2 <= len(children) <= 3
    rank = children[0].rank
    peak = None
    for child in children:
        assert child.rank == rank
        peak = higher(peak, child.peak)
    return Rope(rank+1, peak, children=children)


def join(a, b):
    if a.rank == b.rank:
        return group((a, b))
    if a.rank > b.rank:
        child = join(a.children[-1], b)
        others = a.children[:-1]
        if child.rank == a.rank-1:
            return group(others + (child,))
        assert len(child.children) == 2 and child.rank == a.rank
        if len(others) == 1:
            return group(others + child.children)
        return group((group(others), child))
    child = join(a, b.children[0])
    others = b.children[1:]
    if child.rank == b.rank-1:
        return group((child,) + others)
    assert len(child.children) == 2 and child.rank == b.rank
    if len(others) == 1:
        return group(child.children + others)
    return group((child, group(others)))


def fork(a, b):
    if a is None and b is None:
        return None
    rope = join(a.rope, b.rope) if a and b else (a or b).rope
    return Node(count(a)+count(b), (a or b).first, rope, (), a, b)


def build(h, ordered):
    if not ordered:
        return None
    n = len(ordered)
    assert n <= capacity(h)
    if not h:
        peak = None
        for e in ordered:
            if e.role == 1:
                peak = higher(peak, e)
        page = tuple(ordered)
        return Node(n, ordered[0], Rope(0, peak, page), page)
    return fork(build(h-1, ordered[:n//2]), build(h-1, ordered[n//2:]))


def dump(t):
    if t:
        if t.tray:
            yield from t.tray
        else:
            yield from dump(t.left)
            yield from dump(t.right)


def listing_size(s, a):
    """Lean's Nat.log2 takes zero to zero."""
    return 1 + a * max(1, (s // (a+1)).bit_length())


def listing(t):
    """Return an optimum list in reverse scan order and the visit count."""
    stack = [t.rope if t else None]
    chosen = []
    x = y = None
    visits = 0
    while stack:
        node = stack.pop()
        visits += 1
        if node is None or node.peak is None:
            continue
        high = node.peak.job[1]
        if (x is not None and high < x.job[2] and
                y is not None and high < y.job[2]):
            continue
        if not node.tray:
            stack.extend(reversed(node.children))
            continue
        for e in node.tray:
            if e.role != 1:
                continue
            start = e.job[1]
            if y is None or not start < y.job[2]:
                y = e
            elif x is None or not start < x.job[2]:
                x, y = y, e
            else:
                continue
            chosen.append(e.job)
    chosen.reverse()
    return chosen, visits


def locate(t, h, key):
    offset = 0
    while t and h:
        h -= 1
        if t.right is None or key < t.right.first:
            t = t.left
        else:
            t = t.right
            offset += span(h)
    if t:
        for i, other in enumerate(t.tray, 1):
            if same(key, other):
                return offset + i, other.job
    return None


def change(t, h, key, add):
    """Return the new tree, affected old tickets and the local fee."""
    assert count(t) + add <= capacity(h)
    if h:
        a = t.left if t else None
        b = t.right if t else None
        left = b is None or key < b.first
        child = a if left else b
        if count(child) + add <= capacity(h-1):
            u, old, fee = change(child, h-1, key, add)
            return (fork(u, b) if left else fork(a, u)), old, fee+1

    old = list(dump(t))
    new = sorted(old + [key]) if add else [s for s in old if not same(s, key)]
    return build(h, new), old, len(old)+1


def encode(t, h, p, job):
    i, r, l = (locate(t, h, k)[0] for k in tickets(job))
    assert 0 < l < r < p and 0 < i < p
    return r*p + i, l


def script(t, h, p, job, add, literal):
    """Erase all old addresses before installing any replacements."""
    affected = []
    fee = 1
    new = t
    for k in tickets(job):
        new, old, cost = change(new, h, k, add)
        fee += cost
        affected.extend(v.job for v in old if not same(v.job[0], job[0]))
    removes = [] if add else [encode(t, h, p, job)]
    inserts = [encode(new, h, p, job)] if add else []
    for other in affected:
        x = encode(t, h, p, other)
        y = encode(new, h, p, other)
        if literal or x != y:
            removes.append(x)
            inserts.append(y)
    if not literal:
        removes = list(dict.fromkeys(removes))
        inserts = list(dict.fromkeys(inserts))
    edits = [(z, None) for z, _ in removes] + inserts
    return new, edits, fee
