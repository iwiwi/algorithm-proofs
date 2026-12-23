"""Sparse tree on integer job addresses with a shared binary time counter."""

from __future__ import annotations

from dataclasses import dataclass
from bisect import bisect_left

from frontier import Pair, Reply, fixed, read, revise
from ordered import put
from samples import Growth, Move, NONE, gate, identity


@dataclass(slots=True)
class Tree:
    row: list
    left: Tree | None = None
    right: Tree | None = None
    tokens: list | None = None


def unchanged(p, tree, keep):
    row = tree.row if tree else ()
    return [fixed(p, row, i, i == keep+1) for i in range(keep+2)]


def leaf(p, before, finish, start, keep, hit):
    """A virtual child with one possible job. Past views only lose jobs."""
    blank = Growth.fixed(None)
    messages = [fixed(p, (), 0)]
    after = []
    unit = identity(p)

    def single(l):
        return unit if l is None else gate(p, finish-p, l)

    for i in range(keep+1):
        if i == keep:
            u = v = start
            t = put(None, finish) if v is not None else None
            seen = Growth.start(t)
        else:
            if i < len(before):
                u, t = before[i]
            else:
                u, t = (before[-1][0] if before else None), None
            v = None if hit else u
            seen = Growth.fixed(t)
        lost = frozenset((finish,)) if u != v else NONE
        f = Move(single(u), single(v), lost)
        pair = Pair(f, unit, unit, (lost, NONE, NONE))
        messages.append(Reply(pair, f, (seen, blank, blank), (blank,)*3, seen))
        after.append((v, t))
    return after, messages


class Index:
    """Assign start l or clear at address r * p + handle.

    The user-facing scheduler handles order labels and arena restarts.
    The audit argument installs optional test callbacks on row changes.
    """

    def __init__(self, p, tape=None, audit=None):
        assert p > 1
        self.p = p
        self.height = (p*p).bit_length() + 1
        self.tape = dict(tape or {})
        self.audit = audit
        self.stack = []
        self.visits = 0
        initial = sorted(self.tape)
        for z in initial:
            l = self.tape[z]
            assert 0 <= l < z // p < p
        self.root = self.seed(0, self.height, 0, initial)[0]

    def signals(self, left, right):
        def apply(lines, x):
            for line in lines:
                x = line(x)
            return x

        lines = left + right
        y = apply(lines, 0)
        z = y
        for line in reversed(lines):
            z = line.adj(z)
        if apply(lines, z+1) % self.p != y % self.p:
            return None, None
        return z % self.p, apply(left, z) % self.p

    def pieces(self, t, lo, h, addr):
        if not lo <= addr < lo + (1 << h):
            return [read(self.p, t.row, len(t.row))[0]] if t else []
        if h == 0:
            if addr not in self.tape:
                return []
            return [gate(self.p, addr // self.p - self.p, self.tape[addr])]
        mid = lo + (1 << (h-1))
        return (self.pieces(t and t.left, lo, h-1, addr)
                + self.pieces(t and t.right, mid, h-1, addr))

    def seed(self, lo, h, point, occupied):
        p = self.p
        if not occupied:
            return None, unchanged(p, None, 0)
        if h:
            mid = lo + (1 << (h-1))
            cut = bisect_left(occupied, mid)
            lines = [gate(p, z // p - p, self.tape[z]) for z in occupied]
            a, b = self.signals(lines[:cut], lines[cut:])
            l, u = self.seed(lo, h-1, a, occupied[:cut])
            r, v = self.seed(mid, h-1, b, occupied[cut:])
            tokens = None
        else:
            l = r = None
            tokens, u = leaf(p, [], lo // p, self.tape[lo], 0, False)
            v = unchanged(p, None, 0)
        row, replies = revise(p, [], point, u, v, self.audit)
        return Tree(row, l, r, tokens), replies

    def descend(self, t, lo, h, point, keep, addr, flag):
        p = self.p
        hi = lo + (1 << h)
        hit = lo <= addr < hi
        if not hit and not flag and (not t or len(t.row) <= keep):
            return t, unchanged(p, t, keep)
        self.visits += 1
        if h:
            mid = lo + (1 << (h-1))
            a, b = self.signals(self.pieces(t and t.left, lo, h-1, addr),
                                self.pieces(t and t.right, mid, h-1, addr))
            l, u = self.descend(t and t.left, lo, h-1, a, keep, addr, hit)
            r, v = self.descend(t and t.right, mid, h-1, b, keep, addr, hit)
            tokens = None
        else:
            l = r = None
            tokens, u = leaf(p, t.tokens if t else [], lo // p,
                             self.tape.get(lo), keep, hit)
            v = unchanged(p, None, keep)
        row, replies = revise(p, t.row if t else [], point, u, v, self.audit)
        return Tree(row, l, r, tokens), replies

    def write(self, z, l=None):
        p = self.p
        assert 0 <= z < p*p
        if l is None:
            self.tape.pop(z, None)
        else:
            assert 0 <= l < z // p
            self.tape[z] = l
        rank = 0
        while self.stack and self.stack[-1] == rank:
            self.stack.pop()
            rank += 1
        keep = 1 + len(self.stack)
        self.stack.append(rank)
        self.root, _ = self.descend(self.root, 0, self.height, 0, keep, z, False)

    def triple(self):
        return read(self.p, self.root.row if self.root else (), len(self.stack)+1)

    def answer(self):
        f, _, w = self.triple()
        return -(f(0) // self.p + w(0) // self.p)
