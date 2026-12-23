"""Independent checks for the two-moment index.

Use big integers as bit vectors and ordinary sorting. Both are deliberate
simplifications for testing. The rank tables and all witnesses are built
before answering a question. The proved program uses the word machine.
"""

from bisect import bisect_left
from collections import defaultdict
from functools import lru_cache

from guide import Index, lower, wide_limit


def code(order, key, item, depth):
    """Partial rank in a pivot tree, reserving a code for the pivot."""
    if not depth or len(order) <= 1:
        return 0
    j = len(order)//2
    pivot = key[order[j]]
    if key[item] < pivot:
        return code(order[:j], key, item, depth-1)
    if key[item] > pivot:
        return (1 << depth) + code(order[j:], key, item, depth-1)
    return (1 << depth)-1


def moments(row):
    return sum(row), sum((2*i+1)*v for i, v in enumerate(row))


def narrow(guide, question):
    """Return a resolved position or a single comparison needing refinement."""
    l, r = 0, len(guide)-1
    while l < r:
        j = (l+r+1)//2
        if guide[j] == question[j]:
            return False, j
        if guide[j] < question[j]:
            r = j-1
        else:
            l = j
    return True, l


class Ranks:
    """Simultaneous refinement of aligned lexicographic comparisons.

    A vector is identified by its tuple of keys. All low bits of a guide
    are one and all low bits of a question are zero.
    """

    def __init__(self, rows, bits, stats):
        stats["states"] += 1
        stats["records"] += len(rows)
        keys = len(rows[0])
        ranks = {v: [] for v in rows}
        buckets = defaultdict(list)
        for i in range(keys):
            base = {v: v[i] for v in rows}
            order = sorted(rows, key=base.get)
            for v in rows:
                c = code(order, base, v, bits)
                assert 0 <= c < 1 << (bits+1)
                ranks[v].append(c)
                if i:
                    buckets[i, c].append(v)
        reps, self.which = {}, {}
        self.answers, self.down = {}, {}
        for v in rows:
            if v[0] & 1:
                continue
            m = moments(ranks[v])
            if m in reps:
                assert ranks[v] == reps[m]
                stats["merged"] += 1
            reps[m] = ranks[v]
            self.which[v] = m
        for v in rows:
            if not v[0] & 1:
                continue
            for m, q in reps.items():
                self.answers[v, m] = narrow(ranks[v], q)
                stats["decisions"] += 1
        # A bucket containing just one side can never see a comparison.
        for loc, sub in buckets.items():
            if len({v[0] & 1 for v in sub}) == 2:
                cap = (len(rows)+(1 << bits)-1) >> bits
                assert len(sub) <= cap < len(rows)
                child = Ranks(sub, bits, stats)
                i, _ = loc
                for v in sub:
                    self.down[i, v] = child

    def ask(self, g, q, stats, check):
        state, count = self, 0
        while True:
            got, i = state.answers[g, state.which[q]]
            if got:
                break
            state = state.down[i, g]
            count += 1
        stats["lookups"] += 1
        stats["clashes"] += count
        stats["max_clashes"] = max(count, stats["max_clashes"])
        if check:
            comparisons = [u < v for u, v in zip(g[1:], q[1:])]
            assert comparisons == sorted(comparisons)
            assert i == comparisons.count(False)
        return i


def terminals(b):
    if b.children:
        for child in b.children:
            yield from terminals(child)
    elif b.first < b.stop:
        yield b.stop-1


def windows(start, size, atom, width):
    if size > atom:
        step = max(atom, size//width)
        yield start, size, step
        for a in range(start, start+size, step):
            yield from windows(a, step, atom, width)


def cover(n, l, r):
    return lower(0, n.bit_length()-1, lambda h: r <= ((l >> h)+1) << h)


class WindowIndex(Index):
    def __init__(self, word, debug=False, window_bits=None, rank_bits=None):
        super().__init__(word, "star", debug)
        n = self.n
        b = max(4, wide_limit(self.h, True))
        self.width = 1 << (window_bits or self.h//(b*b)+1)
        self.bits = rank_bits or self.h//b+1
        self.handles = {}
        self.recovered = {}
        self.data = {}
        self.cards = {}
        self.books = {}
        self.from_size = [cover(n, 0, i+1) for i in range(n)]
        self.from_edge = [cover(n, max(0, i-1), i+1) for i in range(n)]
        self.catalogs = defaultdict(set)
        self.stamps = defaultdict(set)
        for _, r in self.history.values():
            self.recover_all(r)
        for key, (solver, _) in self.tables.items():
            self.store(key, solver)
        self.prepare()

    def band_list(self, h, size, floor):
        w, node = self.n, h.roots[size]
        acc = self.p.zero
        taken = 0
        while node is not None and w > 1:
            if taken == self.span:
                yield acc
                taken, acc = 0, self.p.zero
            w //= 2
            if floor < w:
                acc = self.p.splice(h.summary(node[2]), acc)
                node = node[1]
            else:
                floor -= w
                node = node[2]
            taken += 1
        yield self.p.splice(h.summary(node), acc)

    def mask(self, g, w):
        """Place the first reflected jump at the most significant bit."""
        if w == 1:
            return g
        if g not in self.handles:
            lo = self.mask(self.p.right[g], w//2)
            hi = self.mask(self.p.left[g], w//2)
            self.handles[g] = lo + (hi << (w//2))
        return self.handles[g]

    def recover_all(self, r):
        p, n = self.p, self.n

        def save(f):
            if f == p.zero or (r, f) in self.recovered:
                return
            y = lower(0, n, lambda i: p.prefix(f, i, n) > 0)-1
            x = lower(0, len(r.roots), lambda i:
                      p.mass[r.gather(r.roots[i], y, n)] >= p.mass[f])
            assert 0 <= x < len(r.roots) and r.gather(r.roots[x], y, n) == f
            g = r.right(x, y)
            assert g == p.fill(f, y, self.h)
            self.recovered[r, f] = x, y, g
            self.stamps[r].add(self.mask(g, n))

        def enter(v, budget, acc):
            if v is None:
                save(acc)
            elif v[1:] == (None, None):
                save(p.splice(v[0], acc))
            elif budget:
                enter(v[1], budget-1, p.splice(r.summary(v[2]), acc))
                enter(v[2], budget-1, acc)
            else:
                save(acc)

        seen = set()

        def visit(v):
            if v is not None and id(v) not in seen:
                seen.add(id(v))
                enter(v, self.span, p.zero)
                visit(v[1])
                visit(v[2])

        for root in r.roots:
            visit(root)

    def vector(self, zone, value, side):
        _, a, w, step = zone
        # At a fixed position and step, integer order agrees with
        # reflected lexicographic order followed by the side bit.
        result = []
        for i in range(self.width):
            t = a + min(i, w//step-1)*step
            result.append(2*(value(t) & ((1 << t)-(1 << a))) + side)
        return tuple(result)

    def store(self, key, solver):
        r, f, a, w = key
        n = self.n
        atom = max(1, w >> self.stride[w.bit_length()-1])
        dates = sorted(set(terminals(solver[1])))
        plans = {}
        for x in dates:

            @lru_cache(None)
            def win(y):
                g = r.right(x, y)
                return self.lookup(solver, x, g, lambda i: self.price(f, a, w, g, i))

            edges = {}
            for t in range(a, a+w+1, atom):
                y = lower(0, n, lambda j: win(j) < t)
                m = win(y)
                v = max(0, y-1) if m < t else y
                edges[t] = m, win(v), self.mask(r.right(x, y), n)
            entries = {}
            for l, span, step in windows(a, w, atom, self.width):
                zone = r, l, span, step
                h = self.vector(zone, lambda t: edges[t][2], 1)
                self.catalogs[zone].add(h)
                entries[l, span] = (zone, h)
            plans[x] = edges, entries
        self.data[key] = atom, dates, plans

    def prepare(self):
        def mixed(r, a, w, s):
            if s == 0 or s == (1 << w)-1:
                return
            items = slots[r, a, w]
            if s in items:
                return
            items.add(s)
            half = w//2
            mixed(r, a, half, s & ((1 << half)-1))
            mixed(r, a+half, half, s >> half)

        slots = defaultdict(set)
        for r, values in self.stamps.items():
            for m in values:
                mixed(r, 0, self.n, m)
        # Primary sorting by position makes it safe to handle each
        # zone on its own in this reference implementation.
        for zone, hints in self.catalogs.items():
            r, a, w, _ = zone
            questions = set()
            for mask in slots[r, a, w] | {0, (1 << w)-1}:
                q = self.vector(zone, lambda _: mask << a, 0)
                self.cards[zone, mask] = q
                questions.add(q)
            self.books[zone] = Ranks(sorted(hints | questions), self.bits, self.stats)

    def focus(self, key, x, g):
        atom, dates, plans = self.data[key]
        future = dates[bisect_left(dates, x)]
        edges, entries = plans[future]
        _, _, a, w = key
        pending = a
        s = self.mask(g, self.n)

        def leftward(mark, pivot):
            mask = (2 << mark)-1
            return (s & mask) > (pivot & mask)

        while w > atom:
            zone, h = entries[a, w]
            step = zone[3]
            q = self.cards[zone, (s >> a) & ((1 << w)-1)]
            i = self.books[zone].ask(h, q, self.stats, self.debug)
            l = a + min(i, w//step-1)*step
            r = l+step
            m, _, pivot = edges[l]
            if a <= m < l:
                if leftward(m, pivot):
                    return pending, m
                pending = m
            if r < a+w:
                m, right, pivot = edges[r]
                if m < l or m >= r:
                    return pending, right
                if not leftward(m, pivot):
                    return m, right
            a, w = l, step
        return pending, a

    def race(self, r, f, a, w, x, g):
        if w == 1 or not self.p.mass[f]:
            return a
        key = r, f, a, w
        atom = self.data[key][0]

        def child(i):
            assert a <= i < a+w
            u, j, h = f, a, w
            while h > atom:
                h //= 2
                if i < j+h:
                    u = self.p.left[u]
                else:
                    u, j = self.p.right[u], j+h
            return self.race(r, u, j, h, x, g)

        def price(i):
            return self.price(f, a, w, g, i)

        sites = self.focus(key, x, g)
        best = max(sorted(map(child, sites)), key=price)
        if self.debug:
            assert best == max(range(a, a+w), key=price)
        return best

    def ask(self, q):
        l, r, a, b = q
        l, a = l-1, a-1
        k = self.from_size[r-l-1]
        border = ((l >> k)+1) << k
        if border < r:
            k = self.from_edge[border]
        if self.debug:
            assert k == cover(self.n, l, r)
        start = (l >> k) << k
        end = start+(1 << k)
        mid = (start+end+1)//2
        assert start <= l < mid <= r <= end
        L, R = self.history[start, end]
        best = 0
        for f in self.band_list(L, mid-l, a):
            best = max(best, self.p.prefix(f, b, self.n))
            for raw in self.band_list(R, r-mid, self.n-b):
                if not self.p.mass[raw]:
                    continue
                x, y, g = self.recovered[R, raw]
                assert x <= r-mid and y >= self.n-b
                if self.n-y <= a:
                    continue
                i = self.race(R, f, 0, self.n, x, g)
                best = max(best, self.p.prefix(g, self.n-a, self.n)-y,
                           self.price(f, 0, self.n, g, i)-self.n-y)
        self.stats["questions"] += 1
        self.stats["empty"] += best == 0
        return best
