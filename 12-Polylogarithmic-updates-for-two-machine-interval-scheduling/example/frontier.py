"""One spatial vertex. All messages point up, after the children have run.

The formulas follow the order of the paper. A Move records old and new
maps. A Growth records old and new residue sets plus the exact additions.
Replies are local to an edit. Only the Site records are stored in the tree.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from functools import cache

from ordered import Node, get
from samples import Growth, Line, Move, NONE, gate, identity, keys, overlay, reverse

EMPTY = (NONE, NONE, NONE)
BLANK = (None, None, None)


def grow(t, more):
    return tuple(Growth.add(s, d) for s, d in zip(t, more))


def roots(changes):
    return tuple(c.new for c in changes)


def posted(c, first):
    """A cold register need only have transmitted its tiny public signs."""
    return keys(c.new) if first else c.extra


def through(a, c):
    """Last output of a at or below the right boundary in c."""
    return c.inverse().then(a.inverse()).then(a)


def channel(a, c):
    return c.reverse_rise().then(a.reverse_rise()).then(a)


def back_one(p):
    return Line(p, lambda x: x-1, lambda y: y+1)


@dataclass(frozen=True, slots=True)
class Pair:
    f: Move
    before: Line
    after: Line
    loss: tuple

    def forward(self, u, s):
        """Image gains for D after u on s, charged also to F after u."""
        a = self.f
        k, o, j = self.loss
        dirty = k | o | j | frozenset(a.old.after(z) % a.old.p for z in k)
        dirty |= self.before.over(u.dirty) | u.then(a).gains(s)
        d = Move(u.old.then(self.before), u.new.then(self.after), dirty)
        return d.gains(s)

    def reverse(self, s):
        """Motion on s for inverse D. Pair it with inverse F on the same set."""
        a = self.f
        k, o, j = self.loss
        pivots = self.before.inverse().over(k | o | j) | a.old.inverse().over(k)
        pivots |= frozenset(a.new.adj(z-1) % a.new.p for z in o)
        pivots |= a.reverse_rise().gains(s)
        return Move(self.before.inverse(), self.after.inverse(), pivots)


@dataclass(frozen=True, slots=True)
class Reply:
    pair: Pair
    w: Move
    book: tuple
    signs: tuple
    sent: Growth

    @property
    def f(self):
        return self.pair.f


def erased(l, r):
    """Certificates for the horizontal change from old to retained."""
    k, o, j = l.pair.loss
    h, u, v = r.pair.loss
    if not (k or o or j or h or u or v):
        return EMPTY
    a, c, big, d = l.f.old, r.f.old, r.f.new, r.pair.before
    via = through(a, big).then(d)
    prev = back_one(a.p).then(a.inverse()).then(a)
    return (c.over(k) | h,
            big.over(o) | u | through(a, c).then(big).over(h),
            c.over(j) | v | d.over(k) | prev.then(d).over(k)
            | via.over(h | u) | h)


def ship(l, r, prior):
    """Proposals for the edge from the preceding temporal slot."""
    k, o, j = l.book
    h, u, v = r.book
    a, c, big, d = l.f, r.f, prior.f, r.pair
    unit = identity(a.new.p)
    shift = back_one(a.new.p)
    prev = Move(shift, shift).then(a.reverse_rise()).then(a)
    via = channel(a, big)
    return (c.gains(k) | h.extra,
            big.gains(o) | u.extra | channel(a, c).then(big).gains(h),
            c.gains(j) | v.extra | d.forward(Move(unit, unit), k)
            | d.forward(prev, k) | d.forward(via, h) | d.forward(via, u)
            | h.extra)


def placards(l, r):
    """Proposals for tags of the uncorrected child product."""
    k, o, j = l.signs
    h, u, v = r.signs
    c, w = r.f, r.w
    unit = identity(c.new.p)
    via = channel(l.f, c).then(w)
    return (c.gains(k) | h.extra,
            c.gains(o) | u.extra | r.pair.forward(Move(unit, unit), k) | h.extra,
            w.gains(j) | v.extra | c.then(via).gains(k) | via.gains(h))


def duo(a, b, c, d):
    return Line(a.p, lambda x: max(c(b(x)), d(a(x))),
                lambda y: min(b.adj(c.adj(y)), a.adj(d.adj(y))))


def product(l, r):
    f = l.f.then(r.f)
    before = duo(l.f.old, l.pair.before, r.f.old, r.pair.before)
    after = duo(l.f.new, l.pair.after, r.f.new, r.pair.after)
    return Pair(f, before, after, erased(l, r)), l.w.then(r.w)


def selected(a, b, mask):
    def choose(x):
        y = a(x)
        return b(x) if get(mask, y % a.p) else y

    def adj(y):
        x = a.adj(y)
        return b.adj(y) if get(mask, a(x) % a.p) else x

    return Line(a.p, choose, adj)


def response(f, raw, q, cap):
    z = identity(f.p) if cap is None else gate(f.p, cap, f.tip(cap))
    return z.then(Line(f.p, lambda x: max(raw(x), q(x)),
                       lambda y: min(raw.adj(y), q.adj(y))))


def mask_motion(pair, active):
    """Pointwise rise of the response selected by the active labels."""
    a = pair.f
    k, o, j = pair.loss
    dirty = k | o | j | frozenset(a.old.after(z) % a.old.p for z in k)
    dirty |= a.new.over(a.old.inverse().over(k)) | active.extra
    dirty |= a.new.over(a.reverse_rise().gains(active))
    return Move(selected(a.old, pair.before, active.old),
                selected(a.new, pair.after, active.new), dirty)


def cross(a, b):
    return b.inverse().then(Line(a.p, lambda x: min(a(x), b(x)),
                                 lambda y: max(a.adj(y), b.adj(y))))


def passing(a, b, marks):
    x = cross(a.old, b.old)
    y = cross(a.new, b.new)
    dirty = a.dirty | b.dirty | x.over(b.dirty)
    return (a.dirty | b.dirty | a.old.inverse().then(b.old).over(a.dirty)
            | Move(x, y, dirty).gains(marks))


def alarms(raw, q, held, margin, old, new, cap):
    proposed = old.cut(cap) | passing(raw, q, held) | passing(q, raw, margin)

    def released(y):
        x = old.adj(y)
        return old(x) == y < new(x)

    return frozenset(y for y in proposed if released(y))


@dataclass(frozen=True, slots=True)
class Site:
    book: tuple = BLANK
    all_keys: Node | None = None
    other: Node | None = None
    signs: tuple = BLANK
    seen: tuple = BLANK
    active: Node | None = None
    cap: int | None = None
    mature: bool = False
    held: Node | None = None
    margin: Node | None = None
    pages: tuple = BLANK
    mirrors: tuple = BLANK
    sent: Node | None = None

    def echo(self):
        return replace(self, book=BLANK, all_keys=None, other=None, sent=None, pages=BLANK, mirrors=BLANK)

    def query(self, p, x, f, d, w):
        a, b, c = self.pages
        new = overlay(p, a, x, f)
        back = f if new < f and not get(self.book[1], f % p) else d
        return new, overlay(p, b, x, back), overlay(p, c, x, w)

    def backwards(self, p, y, f, d, w, z):
        """f and d are the previous adjoints at y. The first map is
        constant at z on the interval (d,f]. Recover its new value
        at the new right endpoint for the next step.
        """
        a, b, c = self.mirrors
        if not get(self.book[1], z % p):
            d = min(f, reverse(p, a, z-1, d))
        new = reverse(p, a, y, f)
        z = overlay(p, self.pages[0], new, z if new == f else y)
        return new, reverse(p, b, y, d), reverse(p, c, y, w), z


ZERO = Site()


def entry(row, i):
    """Stored ranks start at one. Missing trailing edges are empty."""
    if not i or not row:
        return ZERO
    return row[i-1] if i <= len(row) else row[-1].echo()


def read(p, row, i):
    """The sole way a parent queries a stored child triple."""
    prefix = row[:i]

    @cache
    def triple(x):
        t = (x, x, x)
        for site in prefix:
            t = site.query(p, x, *t)
        return t

    @cache
    def inverse(y):
        t = (y, y, y, y)
        for site in prefix:
            t = site.backwards(p, y, *t)
        return t

    return tuple(Line(p, lambda x, k=k: triple(x)[k],
                      lambda y, k=k: inverse(y)[k]) for k in range(3))


def fixed(p, row, i, birth=False):
    """No temporal change. Expose the last edge in full at a birth."""
    s = entry(row, i)
    a, b, c = read(p, row, i)
    g = Growth.start if birth else Growth.fixed
    return Reply(Pair(Move(a, a), b, b, EMPTY), Move(c, c),
                 tuple(map(g, s.book)), tuple(map(g, s.signs)), g(s.sent))


@dataclass(frozen=True, slots=True)
class Stage:
    """Inputs to the correction, computed before moving between slots."""
    old: Site
    first: bool
    point: int | None
    pair: Pair
    raw: Move
    book: tuple
    all_keys: Growth
    seen: tuple
    routed: frozenset

    @classmethod
    def start(cls, old, first, point, left, right, prior):
        pair, raw = product(left, right)
        book = grow(old.book, ship(left, right, prior))
        added = frozenset().union(*(s.extra for s in book))
        all_keys = Growth.add(old.all_keys, added)
        seen = grow(old.seen, placards(left, right))
        routed = right.w.gains(left.sent) | right.sent.extra
        return cls(old, first, point, pair, raw, book, all_keys, seen, routed)

    def finish(self, activate, prev_shadow, history, row, index, upper):
        x, pair, raw = self.old, self.pair, self.raw
        a = pair.f
        cold = not x.mature
        low, high, mid = self.seen
        if self.first:
            active = Growth.add(None, a.new.cut(self.point))
        else:
            active = Growth.add(x.active, activate | posted(low, cold))
        held = Growth.add(x.held, low.extra | high.extra)
        margin = Growth.add(x.margin, mid.extra | active.extra)

        q = mask_motion(pair, active)
        old = response(a.old, raw.old, q.old, x.cap)
        new = response(a.new, raw.new, q.new, self.point)
        pulse = new.cut(self.point)
        if self.first:
            signs = grow(BLANK, (active.extra, active.extra, pulse))
            changed = shadow = NONE
        else:
            # A historical response has no output strictly between
            # F and D. Keep only the birth label in the public third set.
            signs = grow(x.signs, (active.extra, posted(high, cold), NONE))
            changed = alarms(raw, q, held, margin, old, new, x.cap)
            shadow = posted(held, cold) | posted(margin, cold)

        older = prev_shadow
        if self.first and row:
            older = keys(row[-1].held) | keys(row[-1].margin)
        more = self.routed | self.book[0].extra | self.book[2].extra | older | pulse
        other = Growth.add(x.other, more)
        w = Move(old, new, changed)
        # Keep the generous sample domain local. Pass only levels
        # which have actually witnessed a strict difference.
        if self.first:
            proposed = more
        else:
            rev = w.reverse_rise()
            endpoints = rev.dirty | rev.gains(other)
            proposed = upper.dirty | new.over(endpoints)

        def strict(y):
            i = new.adj(y)
            return get(other.new, y) is not None and new(i) == y < upper.new(i)

        sent = Growth.add(x.sent, frozenset(y for y in proposed if strict(y)))
        pages, mirrors = zip(
            a.reverse_rise().repair(x.pages[0], x.mirrors[0], self.book[0]),
            pair.reverse(self.all_keys).repair(x.pages[1], x.mirrors[1], self.all_keys),
            w.reverse_rise().repair(x.pages[2], x.mirrors[2], other))
        site = Site(roots(self.book), self.all_keys.new, other.new, roots(signs),
                    roots(self.seen), active.new, self.point, not self.first,
                    held.new, margin.new, pages, mirrors, sent.new)
        row.append(site)
        # The parent sees only sampled queries. No descent into grandchildren.
        f, d, v = read(a.new.p, row, index)
        b, e, u = (f, d, v) if self.first else read(a.new.p, history, index)
        info = Pair(Move(b, f, a.dirty), e, d, pair.loss)
        return shadow, Reply(info, Move(u, v, changed), self.book, signs, sent)


def revise(p, row, point, left, right, audit=None):
    """Keep a prefix of slots and give the merged suffix a new last slot."""
    last = len(left) - 1
    stages = [None]
    for i in range(1, last+1):
        first = i == last
        old = ZERO if first else entry(row, i)
        stages.append(Stage.start(old, first, point if first else None,
                                  left[i], right[i], right[i-1]))

    activate = [NONE] * (last+1)
    tail = stages[-1].pair.f.new.cut(point)
    for i in range(last-1, 0, -1):
        # Only K and O are inherited at activation. The sample
        # for D still uses the full union, including J.
        k, o, _ = stages[i+1].book
        added = frozenset(z for z in k.extra | o.extra
                          if get(k.old, z) is None and get(o.old, z) is None)
        # Activation is nested toward the older end. Discard a key
        # once this position already has it.
        tail = frozenset(z for z in tail | added | stages[i].pair.loss[1]
                         if get(stages[i].old.active, z) is None)
        activate[i] = tail

    output = []
    replies = [fixed(p, (), 0)]
    shadow = NONE
    for i in range(1, last+1):
        t = stages[i]
        shadow, reply = t.finish(activate[i], shadow, row, output, i, replies[-1].w)
        if audit:
            audit(t, reply, output[-1], replies[-1])
        replies.append(reply)
    return output, replies
