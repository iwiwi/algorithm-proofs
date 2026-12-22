"""Small-instance implementation of the single repair level.

The proof uses the rotation system. Here integer coordinates give the cycle
circulation, explicit routes give first meetings and we can scan DDG entries.
The Python representation and its assertion scans do not model the clock.
"""
from collections import defaultdict
from heapq import heapify, heappop, heappush
from math import inf

from .ordered import ActiveRows, INF, ZERO
from .plane import Layout, Region, key


def wrap(cost):
    return INF if cost == inf else (0, cost, 0, 0, 0)


def scalar(value):
    return inf if value == INF else value[1]


class Packing:
    """Positive integer price, hop count, signed cross product."""
    def __init__(self, points, edges, limit):
        n = len(points)
        self.turn = {}
        for a, b in edges:
            x, y = points[a]
            u, v = points[b]
            self.turn[a, b] = x*v-y*u
            self.turn[b, a] = y*u-x*v
        maximum = max(abs(z) for z in self.turn.values())
        self.limit = limit
        self.fee = (n+1)*limit+1
        self.pad = 1+2*n*maximum
        self.scale = 1+n*(self.pad+maximum)
        self.ceiling = self.scale*(n*self.fee+1)

    def edge(self, weights, arc):
        return weights.get(arc, self.fee)*self.scale+self.pad+self.turn[arc]

    def decode(self, d):
        return None if d >= self.fee*self.scale else d//self.scale

    def from_oracle(self, tup):
        dummy, value, hops, turn = tup
        return (self.fee*dummy+value)*self.scale+self.pad*hops+turn


class PackedLayout(Layout):
    def __init__(self, layout, packing):
        super().__init__(layout.coords, layout.faces, layout.cells, layout.owner)
        self.packing = packing

    def lift(self, weights, u, v):
        return wrap(self.packing.edge(weights, (u, v)))


def dijkstra(adj, starts, paths=False):
    """Scalar search on a union of child graphs or on its cold restriction."""
    dist = dict(starts)
    route = {s: (s,) for s in starts}
    q = [(d, s) for s, d in starts.items() if d != inf]
    heapify(q)
    while q:
        d, u = heappop(q)
        if d != dist[u]:
            continue
        for v, w, p in adj.get(u, ()):
            z = d+w
            if z < dist.get(v, inf):
                dist[v] = z
                if paths:
                    route[v] = route[u]+p[1:]
                heappush(q, (z, v))
    return dist, route


def network(rects, reverse=False, active=None):
    adj = defaultdict(list)
    for r in rects:
        for u in r.rows:
            if active is not None and u not in active:
                continue
            for v in r.cols:
                if active is not None and v not in active:
                    continue
                d = scalar(r.weight(u, v))
                if reverse:
                    adj[v].append((u, d, None))
                else:
                    adj[u].append((v, d, r.route(u, v)))
    return adj


class Metric:
    """Lower-level child tables. A search can expose interior terminals."""
    def __init__(self, layout, weights):
        self.region = Region(layout, weights, check=True)
        self.weight = self.region.weights
        self.ports = self.region.ports
        self.rows = tuple((i, v) for i, cell in enumerate(self.region.cells)
                          for v in cell.ports)
        self.first = {}
        for row in self.rows:
            self.first.setdefault(row[1], row)
        self.entries = set(self.rows)
        self.ceiling = layout.packing.ceiling
        self.reindex()

    def reindex(self):
        self.adjs = {}
        self.calls = {}

    def replace(self, e, c):
        i = self.region.update(e, c)
        self.reindex()
        return i

    def net(self, extra=(), reverse=False):
        op = tuple(sorted({self.region.interiors[v] for v in extra
                           if v in self.region.interiors}))
        if (op, reverse) not in self.adjs:
            self.adjs[op, reverse] = network(self.region.opened(extra), reverse)
        return self.adjs[op, reverse]

    def scan(self, x, target=None, reverse=False):
        h = (x, target if target in self.region.interiors else None, reverse)
        if h not in self.calls:
            extra = [x] if h[1] is None else [x, target]
            self.calls[h] = dijkstra(self.net(extra, reverse), {x: 0}, not reverse)
        return self.calls[h]

    def forward(self, x):
        return self.scan(x)[0]

    def into(self, x):
        return self.scan(x, reverse=True)[0]

    def meet(self, a, b, v):
        left = self.scan(a, v)[1][v]
        right = self.scan(b, v)[1][v]
        i = -1
        while -i < min(len(left), len(right)) and left[i-1] == right[i-1]:
            i -= 1
        return left[i]


class Profiles:
    """Cache global minima before offsets are known. Repeated sites allowed."""
    def __init__(self, n, base, cap, stats):
        assert n > 0
        self.base = base
        self.n, self.cap = n, cap
        self.stats = stats
        self.ids = range(len(base))
        self.pivot = {(x, y): min(range(n), key=lambda i: base[x][i]-base[y][i])
                      for x in self.ids for y in self.ids}

    def chart(self, shift):
        assert len(shift) == len(self.base)
        if not shift:
            self.stats['empty_charts'] += 1
            return lambda i: self.cap
        self.stats['charts'] += 1
        seen = set()

        def cost(i, x):
            return self.base[x][i]+shift[x]

        def split(l, r, depth):
            x = min(self.ids, key=lambda x: cost(l, x))
            for y in self.ids:
                pivot = self.pivot[y, x]
                if cost(r-1, y) < cost(r-1, x) or (
                        l <= pivot < r and cost(pivot, y) < cost(pivot, x)):
                    assert l+1 < r
                    assert (depth, x, y) not in seen
                    seen.add((depth, x, y))
                    self.stats['chart_splits'] += 1
                    self.stats['hidden_splits'] += cost(r-1, x) <= cost(r-1, y)
                    m = (l+r)//2
                    return m, split(l, m, depth+1), split(m, r, depth+1)
            return x

        root = split(0, self.n, 0)

        def value(i):
            t = root
            while isinstance(t, tuple):
                t = t[1] if i < t[0] else t[2]
            return min(self.cap, cost(i, t))

        # Independent exhaustive check of every leaf, including ties.
        for i in range(self.n):
            assert value(i) == min(self.cap, min(cost(i, x) for x in self.ids))
        self.stats['chart_entries'] += self.n
        return value


class Offers:
    """Mutable row-minimum structures on each child, per source."""
    def __init__(self, metric, source_index, slots):
        self.idx = source_index
        self.trees = {}
        for child in range(len(metric.region.cells)):
            self.rebuild(metric, child, slots)

    def rebuild(self, metric, child, slots):
        trees = [ActiveRows(r) for r in metric.region.cells[child].rects]
        self.trees[child] = trees
        for tree in trees:
            for i, v in enumerate(tree.rows):
                if (child, v) in slots:
                    tree.put(i, wrap(slots[child, v][self.idx]))

    def put(self, row, d):
        i, v = row
        for tree in self.trees[i]:
            if v in tree.ri:
                tree.put(tree.ri[v], wrap(d))

    def price(self, row):
        i, v = row
        return min((scalar(tree.query(tree.ci[v])[0]) for tree in self.trees[i]
                    if v in tree.ci), default=inf)


class Group:
    def __init__(self, m, src, quota, stats):
        self.src, self.q, self.stats = src, quota, stats
        self.a, self.b = src[0], src[-1]
        self.slots = {}
        self.key = {}
        self.trees = [Offers(m, i, self.slots) for i in range(len(src))]
        self.repair(m, None)

    def price(self, i, row):
        if row in self.slots:
            return self.slots[row][i]
        if row in self.exceptions:
            return self.exceptions[row][i]
        return self.protected[row[1]][i]

    def classify(self, m):
        # Two endpoint searches, followed by three searches per heavy key.
        left, right = m.forward(self.a), m.forward(self.b)
        self.bins = defaultdict(list)
        self.key = {}
        for r in m.rows:
            v = r[1]
            self.key[v] = left[v]-right[v]
            self.bins[self.key[v]].append(r)
        self.sites = []
        self.protected = {}
        count = 0
        for rows in self.bins.values():
            if len(rows) <= self.q:
                continue
            self.stats['heavy_keys'] += 1
            meet = m.meet(self.a, self.b, rows[0][1])
            incoming = m.into(meet)
            outgoing = m.forward(meet)
            self.sites.append((tuple(incoming[s] for s in self.src), outgoing))
            initial = {s: m.ceiling-incoming[s] for s in self.src}
            shifted = dijkstra(m.net(), initial)[0]
            for _, v in rows:
                assert meet == m.meet(self.a, self.b, v)
                if shifted[v] == m.ceiling + outgoing[v]:
                    self.protected[v] = tuple(incoming[s]+outgoing[v] for s in self.src)
                    count += 1
                else:
                    self.stats['uncertified_heavy'] += 1
        assert self.q*len(self.sites) <= len(m.rows)
        self.stats['covered_occurrences'] += count

    def filled(self):
        selected = set(self.slots)
        for rows in self.bins.values():
            remaining = self.q - sum(r in self.slots for r in rows)
            assert remaining >= 0
            fresh = [r for r in rows if r not in self.slots]
            selected.update(fresh[:remaining])
        return selected

    def sample(self, m, e, to_tail):
        tail = e[0]
        meet = m.meet(self.a, self.b, tail)
        into = m.into(meet)
        defect = any(to_tail[s]+into[self.a] != into[s]+to_tail[self.a] for s in self.src)
        out = {}
        for v in m.ports:
            row = m.first[v]
            out[v] = (self.price(0, row)-to_tail[self.a],
                      self.price(-1, row)-to_tail[self.b])
        return defect, out

    def delete(self, test, peak, after):
        defect, sample = test
        old = len(self.slots)
        self.warned = set()
        self.stats['tail_defects'] += defect
        for v, (x, y) in sample.items():
            endpoint = x == after[v] or y == after[v]
            flank = x != y and max(x, y) == peak[v]
            self.stats['asymmetric_alarms'] += flank and not endpoint and not defect
            if defect or endpoint or flank:
                self.warned.add(v)
        lost = [r for r in self.slots if r[1] in self.warned]
        for row in lost:
            del self.slots[row]
            for tree in self.trees:
                tree.put(row, inf)
        self.stats['lost'] += len(lost)
        self.stats['survivors'] += len(self.slots)
        assert old == len(lost)+len(self.slots)
        return len(lost)

    def repair(self, m, owner):
        previous = self.key
        self.classify(m)
        if owner is not None:
            for tree in self.trees:
                tree.rebuild(m, owner, self.slots)
        for _, v in self.slots:
            assert previous[v] == self.key[v]
        wanted = self.filled()
        new = wanted-self.slots.keys()
        need = {r for r in m.rows if r not in self.slots and r[1] not in self.protected}
        shared = {r[1]: val for r, val in self.slots.items()}
        warm_extra = {r for r in need if r[1] in shared}
        cold = need-warm_extra
        unknown = {v for _, v in cold}
        assert {r for r in m.rows if r[1] in unknown} == cold
        self.stats['temporary_warm'] += len(warm_extra)
        self.stats['cold_occurrences'] += len(cold)
        self.stats['gained'] += len(new)
        self.stats['pending'] += len(need)
        assert all(r in new or len(self.bins[self.key[r[1]]]) > self.q for r in need)
        for row in warm_extra:
            for i, tree in enumerate(self.trees):
                tree.put(row, shared[row[1]][i])
        profiles = Profiles(len(self.src), [a for a, _ in self.sites], m.ceiling, self.stats)
        charts = {v: profiles.chart([b[v] for _, b in self.sites]) for v in unknown}
        crop = network(m.region.rects, active=unknown)
        sources = defaultdict(list)
        for r in cold:
            sources[r[1]].append(r)
        fixed = []
        for i, (s, tree) in enumerate(zip(self.src, self.trees)):
            seeds = {}
            for v in unknown:
                direct = min(tree.price(r) for r in sources[v])
                # Check the mutable trees against all currently enabled rows.
                assert direct == min((shared[u][i] + scalar(m.region.cells[c].labels[u][v])
                                      for c, _ in sources[v]
                                      for c1, u in self.slots.keys() | warm_extra if c1 == c),
                                     default=inf)
                detour = charts[v](i)
                self.stats['meeting_best'] += detour < min(m.ceiling, direct)
                self.stats['direct_best'] += direct < detour
                seeds[v] = 0 if v == s else min(direct, detour)
            found, _ = dijkstra(crop, seeds)
            self.stats['cold_relaxations'] += sum(found[v] < seeds[v] for v in unknown)
            fixed.append(found)
        for row in warm_extra:
            for tree in self.trees:
                tree.put(row, inf)
        self.exceptions = {}
        for row in new | need:
            v = row[1]
            if v in self.protected:
                val = self.protected[v]
            elif v in shared:
                val = shared[v]
            else:
                val = tuple(d[v] for d in fixed)
            if row not in new:
                # Nonselected rows without a certificate also need an
                # explicit price but may not participate in direct offers.
                self.exceptions[row] = val
                self.stats['nonselected_explicit'] += 1
                continue
            self.slots[row] = val
            for i, tree in enumerate(self.trees):
                tree.put(row, val[i])
        for row in m.rows:
            # Materialize the implicit read interface, no fresh search.
            for i in range(len(self.src)):
                assert self.price(i, row) < m.ceiling
        return len(new), len(need)


class Shore:
    def __init__(self, m, points, width, quota, stats):
        self.points = tuple(points)
        self.groups = [Group(m, self.points[i:i+width], quota, stats)
                       for i in range(0, len(points), width)]
        self.where = {s: (g, i) for g in self.groups for i, s in enumerate(g.src)}
        self.H, self.width, self.stats = quota, width, stats
        self.M, self.g = len(m.rows), len(self.groups)

    def credit(self):
        return 2*(self.M*self.g-sum(len(g.slots) for g in self.groups))

    def charge(self):
        return 3*(5*self.M+self.H*self.g)+self.M

    def delete(self, m, e):
        tail, tip = e
        to_tail = m.into(tail)
        after = {v: m.region.layout.packing.edge(m.weight, e)+m.forward(tip)[v]
                 for v in m.ports}
        tests = [g.sample(m, e, to_tail) for g in self.groups]
        peak = {v: max(max(d[v]) for _, d in tests) for v in m.ports}
        assert sum(t[0] for t in tests) <= 1
        lost = sum(g.delete(test, peak, after) for g, test in zip(self.groups, tests))
        assert lost <= 5*self.M+self.H*self.g
        return lost

    def repair(self, m, owner, credit, lost):
        recovered = [g.repair(m, owner) for g in self.groups]
        gained, pending = (sum(z) for z in zip(*recovered))
        assert pending <= gained+self.M
        assert credit+2*lost == self.credit()+2*gained
        work = lost+gained+pending
        assert work+self.credit() <= self.charge()+credit
        self.stats['face_ledgers'] += 1
        return (self.width+1)*work

    def lookup(self, s, row):
        g, i = self.where[s]
        return g.price(i, row)


class Tile:
    def __init__(self, layout, weights, packing, width, quota, z, stats):
        self.layout = PackedLayout(layout, packing)
        self.width, self.quota, self.z, self.stats = width, quota, z, stats
        self.marks = set(v for f in self.layout.faces for v in f.verts)
        self.fresh(weights)
        self.limit = 2*(width+1)*sum(f.g*f.M for f in self.faces)
        self.rate = z**15+1+self.limit//(z*z)

    def fresh(self, weights):
        self.true = Metric(self.layout, weights)
        self.hi = Metric(self.layout, weights)
        self.L = []
        self.faces = [Shore(self.hi, f.source_order(), self.width, self.quota, self.stats)
                      for f in self.layout.faces]
        self.overlay()

    def overlay(self):
        packing = self.layout.packing
        self.upper = defaultdict(list)
        self.prices = {}
        for f in self.faces:
            src = f.points
            left = [self.hi.into(e[0]) for e in self.L]
            right = [self.true.forward(e[1]) for e in self.L]
            vals = [packing.edge(self.true.weight, e) for e in self.L]
            profiles = Profiles(len(src), [[d[s] for s in src] for d in left],
                                packing.ceiling*2, self.stats)
            for target in self.marks:
                shift = [z+d[target] for z, d in zip(vals, right)]
                chart = profiles.chart(shift)
                for i, source in enumerate(src):
                    high = f.lookup(source, self.hi.first[target])
                    correction = chart(i)
                    self.stats['saved_by_overlay'] += correction < high
                    p = min(high, correction)
                    self.prices[source, target] = p
                    if target != source:
                        self.upper[source].append((target, p, None))

    def credit(self):
        return (self.width+1)*sum(f.credit() for f in self.faces)+self.rate*len(self.L)

    def edit(self, e, v):
        self.stats['assignments'] += 1
        self.stats['decreases'] += v < self.true.weight[e]
        self.stats['increases'] += v > self.true.weight[e]
        self.stats['same'] += v == self.true.weight[e]
        self.stats['repeated_sites'] += e in self.L
        self.stats['hidden_tails'] += e[0] in self.hi.region.interiors
        credit = self.credit()
        z, h = self.z, self.width
        count = len(self.hi.region.cells)
        width = len(self.hi.region.cells[self.layout.owner[key(e)]].ports)
        regular = len(self.faces)
        payment = 0
        for f in self.faces:
            regular += z**11 + f.g + z**11*f.g + (h+1)*((2*count+width+1)*f.g)
            payment += (h+1)*f.charge()
        bill = self.rate + z**15 + regular + payment
        if len(self.L)+1 == z*z:
            self.fresh({**self.true.weight, e: v})
            self.stats['restarts'] += 1
            work = z**17
        else:
            before = [(f.credit(), f.delete(self.hi, e)) for f in self.faces]
            self.true.replace(e, v)
            owner = self.hi.replace(e, max(self.hi.weight[e], v))
            variable = sum(f.repair(self.hi, owner, c, lost)
                           for f, (c, lost) in zip(self.faces, before))
            self.L.insert(0, e)
            self.overlay()
            work = z**15 + regular + variable
        assert work+self.credit() <= credit+bill
        assert self.credit() <= self.limit+(z**17+self.limit+z*z)
        self.stats['epoch_ledgers'] += 1
        return work, bill

    def expose(self, x, y):
        extra = [v for v in (x, y) if v in self.layout.coords and v not in self.marks]
        return self.true.net(extra) if extra else self.upper


class Online:
    """Root over tiles. Only the owner stores a genuine price on a seam."""
    def __init__(self, layouts, prices, limit, width, quota, z, stats):
        self.stats = stats
        self.owner = {}
        points = {}
        for i, layout in enumerate(layouts):
            for e in layout.owner:
                self.owner.setdefault(e, i)
            for v, p in layout.coords.items():
                assert v not in points or points[v] == p
                points[v] = p
        self.points = points
        self.packing = Packing(points, self.owner, limit)
        self.tiles = [Tile(layout, {e: w for e, w in prices.items() if self.owner[key(e)] == i},
                           self.packing, width, quota, z, stats)
                      for i, layout in enumerate(layouts)]
        self.work, self.fund = 0, sum(t.credit() for t in self.tiles)

    def edit(self, e, v):
        assert 0 <= v <= self.packing.limit
        work, bill = self.tiles[self.owner[key(e)]].edit(e, v)
        self.work += work
        self.fund += bill
        assert self.work + sum(t.credit() for t in self.tiles) <= self.fund
        self.stats['global_ledgers'] += 1

    def ask(self, x, y):
        graphs = [t.expose(x, y) for t in self.tiles]
        self.stats['ordered_queries'] += 1
        self.stats['marked_only'] += all(g is t.upper for g, t in zip(graphs, self.tiles))
        q = [(0, x)]
        seen = set()
        while q:
            d, u = heappop(q)
            if u in seen:
                continue
            if u == y:
                return self.packing.decode(d)
            seen.add(u)
            for adj in graphs:
                for w, cost, _ in adj.get(u, ()):
                    if w not in seen:
                        heappush(q, (cost+d, w))
        return None
