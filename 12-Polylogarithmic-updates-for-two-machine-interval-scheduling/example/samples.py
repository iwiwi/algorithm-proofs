"""Degree-one lifts, growing residue sets and sampled image repair.

Each Line maps integers to integers. A residue set describes all its
translates by the period. Only tree roots and integers survive an edit.
"""

from __future__ import annotations

from bisect import bisect_right
from dataclasses import dataclass
from functools import cache

from ordered import Node, ceiling, get, items, next_key, put

NONE = frozenset()


class Line:
    """Use a known adjoint if possible. Otherwise bisect one turn."""

    __slots__ = "p", "at", "adj"

    def __init__(self, p, at, adj=None):
        self.p = p
        self.at = at
        if adj is None:
            @cache
            def adj(y):
                off = p * ((y - at(0)) // p)
                return off + bisect_right(range(p), y - off, key=at) - 1
        self.adj = adj

    def __call__(self, x):
        return self.at(x)

    def then(self, g):
        return Line(self.p, lambda x: g(self.at(x)), lambda y: self.adj(g.adj(y)))

    def inverse(self):
        return Line(self.p, self.adj, lambda y: self.at(y+1) - 1)

    def over(self, s):
        return frozenset(self.at(x) % self.p for x in s)

    def tip(self, x):
        return self.adj(self.at(x))

    def after(self, y):
        return self.at(self.adj(y) + 1)

    def cut(self, pnt):
        return NONE if pnt is None else frozenset((self.at(pnt) % self.p,))


def identity(p):
    return Line(p, lambda x: x, lambda y: y)


def gate(p, v, u):
    return Line(p, lambda x: min(x, v - p * ((u-x) // p)),
                lambda y: max(y, u + p * ((y-v) // p)))


def keys(t):
    return frozenset(x for x, _ in items(t))


@dataclass(frozen=True, slots=True)
class Growth:
    old: Node | None
    new: Node | None
    extra: frozenset

    @classmethod
    def add(cls, root, proposed):
        fresh = frozenset(z for z in proposed if get(root, z) is None)
        t = root
        for z in fresh:
            t = put(t, z)
        return cls(root, t, fresh)

    @classmethod
    def fixed(cls, root):
        return cls(root, root, NONE)

    @classmethod
    def start(cls, root):
        return cls(None, root, keys(root))


def pre(f, t, y):
    """Least x in the periodic set t with f(x) = y, if one exists."""
    if t is not None:
        x = next_key(f.p, t, f.adj(y-1)+1)
        if x <= f.adj(y):
            return x
    return None


@dataclass(frozen=True, slots=True)
class Move:
    """dirty covers old output residues that change on the sample domain."""

    old: Line
    new: Line
    dirty: frozenset = NONE

    def then(self, b):
        return Move(self.old.then(b.old), self.new.then(b.new),
                    b.dirty | b.old.over(self.dirty))

    def reverse_rise(self):
        """For a pointwise rise. The adjoints of the old dirty outputs suffice."""
        return Move(self.old.inverse(), self.new.inverse(),
                    self.old.inverse().over(self.dirty))

    def candidates(self, s):
        p = self.old.p
        result = set(self.new.over(s.extra))
        if s.old:
            for y in self.dirty:
                x = next_key(p, s.new, self.old.adj(y-1)+1)
                stop = self.old.adj(y)
                while x <= stop:
                    z = self.new(x)
                    result.add(z % p)
                    x = next_key(p, s.new, self.new.adj(z)+1)
        return result

    def gains(self, s):
        """Exact gains, including newly exposed images on old plateaus."""
        return frozenset(y for y in self.candidates(s) if pre(self.old, s.old, y) is None)

    def repair(self, page, mirror, s):
        """Maintain both orders of the sample. In the reverse order
        negate both coordinates to use the same periodic ceiling search.
        """
        p = self.old.p
        changed = self.dirty | self.candidates(s)
        for y in changed:
            x = get(page, y)
            if x is not None:
                mirror = put(mirror, (-x) % p, None)
        for y in changed:
            x = pre(self.new, s.new, y)
            page = put(page, y, x)
            if x is not None:
                z = (-x) % p
                mirror = put(mirror, z, z+x-y)
        return page, mirror


def reverse(p, t, y, default):
    if t is None:
        return default
    return max(default, -ceiling(p, t, -y)[1])


def overlay(p, t, x, default):
    if t is None:
        return default
    return min(default, ceiling(p, t, x)[1])
