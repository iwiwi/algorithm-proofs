"""Audit every visited historical site, every residue and every sample.

These tests intentionally use scans and explicit time versions. They also
exercise repeated assignments and absent erasures of the integer interface.
"""

from pathlib import Path
from random import Random
import sys

from check import exhaustive, greedy
from reference import Lift, maps, residual
from scalar import samples

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "example"))
from frontier import read
from ordered import items
from samples import keys
from tree import Index


def dense(p, f):
    return Lift(f(x) for x in range(p))


def coverage(p, sets, f, d, big, higher):
    k, o, j = sets
    assert all(z in range(p) for z in k | o | j)
    for x in range(p):
        assert f(x) <= big(x) and d(x) <= higher(x)
        if f(x) < big(x):
            assert f(x) % p in k
            if big(x) < d(x):
                assert big(x) % p in o
        if d(x) < higher(x):
            assert f(x) % p in k or d(x) % p in k
            if d(x) != big(x):
                assert d(x) % p in j


def tags(p, marks, a, b, u):
    front, high, middle = map(keys, marks)
    for x in range(p):
        assert a(x) <= u(x)
        if a(x) < u(x):
            assert a(x) % p in front
            if u(x) < b(x):
                assert u(x) % p in middle
        if b(x) < u(x):
            assert b(x) % p in high


def compare(p, f, d, raw, site):
    """Evaluate the correction literally, independent of the stored tables."""
    active = keys(site.active)
    assert keys(site.signs[0]) == active
    assert len(keys(site.signs[2])) <= 1
    assert keys(site.all_keys) == frozenset().union(*map(keys, site.book))
    assert keys(site.held) == keys(site.seen[0]) | keys(site.seen[1])
    assert keys(site.margin) == active | keys(site.seen[2])
    if site.mature:
        assert site.cap is None and keys(site.seen[0]) <= active
    else:
        assert all(len(keys(t)) <= 1 for t in site.signs)
    tags(p, site.seen, f, d, raw)
    base = dense(p, f)
    secondary = dense(p, d)
    top = site.cap
    values = []
    for x in range(p):
        assert f(x) <= d(x) <= base(base.tip(x)+1)
        y = x if top is None else min(x, top - p*((base.tip(top)-x)//p))
        side = d(y) if f(y) % p in active else f(y)
        values.append(max(raw(y), side))
    response = Lift(values)
    tags(p, site.signs, f, d, response)
    for page, mirror, domain, g in zip(site.pages, site.mirrors,
                                       (site.book[0], site.all_keys, site.other),
                                       (base, secondary, response)):
        sample = samples(p, keys(domain), g.adj)
        assert dict(items(page)) == sample
        assert dict(items(mirror)) == {(-x) % p: (-x) % p + x-y for y, x in sample.items()}
    return response


class Audit:
    def __init__(self):
        self.sites = self.rises = self.alternations = self.merged = 0

    def __call__(self, stage, reply, site, upper):
        self.sites += 1
        p = stage.pair.f.new.p
        q = stage.pair
        w = compare(p, q.f.new, q.after, stage.raw.new, site)
        assert w.values == dense(p, reply.w.new).values
        now = frozenset(w(x) % p for x in range(p) if w(x) < upper.w.new(x))
        assert keys(site.sent) == now | keys(stage.old.sent)
        assert keys(site.sent) <= keys(site.other)
        assert reply.sent.extra == now - keys(stage.old.sent)
        assert dense(p, q.f.new).values == dense(p, reply.f.new).values
        assert dense(p, q.after).values == dense(p, reply.pair.after).values
        if stage.first:
            return
        old = compare(p, q.f.old, q.before, stage.raw.old, stage.old)
        assert old.values == dense(p, reply.w.old).values
        coverage(p, q.loss, q.f.old, q.before, q.f.new, q.after)
        assert all(old(x) <= w(x) for x in range(p))
        exact = {old(x) % p for x in range(p) if old(x) < w(x)}
        assert reply.w.dirty == exact
        self.rises += len(exact)
        self.alternations += len(exact - stage.raw.dirty)

    def row(self, p, tree, versions, lo, h):
        hi = lo + (1 << h)
        groups = [sorted((z, l) for z, l in g.items() if lo <= z < hi) for g in versions]
        if tree is None:
            assert all(not tape for tape in groups)
            return
        row = tree.row
        assert 0 < len(row) <= len(versions)
        big = higher = top = Lift(range(p))
        for i, tape in enumerate(groups, 1):
            f, d, w = read(p, row, i)
            expected, diag = maps(p, tape)
            for line in (f, d, w):
                literal = dense(p, line)
                assert all(line.adj(x) == literal.adj(x) for x in range(p))
            w = dense(p, w)
            for x in range(p):
                assert f(x) == expected(x)
                assert d(x) == min(expected(x)+p, diag(x))
                assert w(x) <= top(x)
                if i == len(groups):
                    cap = row[-1].cap
                    assert w(x) == (expected(x) if cap is None else residual(p, tape, cap, x))
            if i <= len(row):
                s = row[i-1]
                coverage(p, tuple(map(keys, s.book)), f, d, big, higher)
                for x in range(p):
                    if w(x) < top(x):
                        assert w(x) % p in keys(s.sent)
                if i > 1:
                    assert keys(s.active) | keys(s.book[0]) | keys(s.book[1]) <= keys(row[i-2].active)
            else:
                assert groups[i-1] == groups[i-2]
            big, higher, top = f, d, w
        if h:
            self.row(p, tree.left, versions, lo, h-1)
            self.row(p, tree.right, versions, lo + (1 << (h-1)), h-1)

    def trace(self, p, tape, ops):
        ix = Index(p, tape, self)
        versions = [tape.copy()]
        age = 0

        def check():
            self.row(p, ix.root, versions, 0, ix.height)
            assert ix.tape == versions[-1]
            jobs = [(l, z//p) for z, l in ix.tape.items()]
            assert ix.answer() == greedy(jobs)[0]
            if len(jobs) <= 11:
                assert ix.answer() == exhaustive(jobs)

        check()
        for z, l in ops:
            now = versions[-1].copy()
            if l is None:
                now.pop(z, None)
            else:
                now[z] = l
            age += 1
            keep = age.bit_count()
            for g in versions[:keep]:
                g.pop(z, None)
            self.merged += len(versions)-keep
            versions = versions[:keep] + [now]
            ix.write(z, l)
            assert sum(1 << j for j in ix.stack) == age
            check()


def verify():
    if not __debug__:
        raise RuntimeError("Please enable Python assertions.")
    audit = Audit()
    rnd = Random(31520)
    traces = edits = 0
    for p in (2, 3, 4, 5, 7, 11, 16):
        tape = {(i+1)*p+i: i for i in range(p-1)}
        ops = []
        for i in range(64):
            if i % 8 < 4:
                z = p + 1
                l = None if i % 2 else 0
            else:
                r = rnd.randrange(1, p)
                z = r*p + rnd.randrange(p)
                l = None if i % 4 == 0 else rnd.randrange(r)
            ops.append((z, l))
        audit.trace(p, tape, ops)
        edits += len(ops)
        traces += 1
    print(f"Full row audit passed for {traces} traces and {edits} writes "
          f"including {audit.merged} swallowed ranks")
    print(f"Checked {audit.sites} updated sites and {audit.rises} strict releases, "
          f"including {audit.alternations} outside the raw composition cover")


if __name__ == "__main__":
    verify()
