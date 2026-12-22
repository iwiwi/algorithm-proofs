"""Exact ordered labels, implicit Monge rectangles and searches in DDG unions.

This small-instance executable uses Python lists for some dynamic sequences.
It implements the comparisons of the proof, not its word-RAM timings.
"""
from bisect import bisect_right
from dataclasses import dataclass
from heapq import heappop, heappush
from itertools import count

ZERO = (0, 0, 0, 0, 0)
INF = (10**12, 0, 0, 0, 0)


def add(a, b):
    if a == INF or b == INF:
        return INF
    return (a[0]+b[0], a[1]+b[1], a[2]+b[2], a[3]+b[3], a[4]+b[4])


def sub(a, b):
    assert a != INF and b != INF
    return (a[0]-b[0], a[1]-b[1], a[2]-b[2], a[3]-b[3], a[4]-b[4])


def lower(n, pred):
    """First true index, with a true sentinel at n."""
    lo, hi = 0, n
    while lo < hi:
        mid = (lo+hi)//2
        if pred(mid):
            hi = mid
        else:
            lo = mid+1
    return lo


@dataclass
class Rect:
    rows: tuple
    cols: tuple
    weight: object
    route: object = None

    def check(self):
        for a, b in zip(self.rows, self.rows[1:]):
            for c, d in zip(self.cols, self.cols[1:]):
                assert add(self.weight(a, c), self.weight(b, d)) <= add(
                    self.weight(a, d), self.weight(b, c)), (self, a, b, c, d)

    def restrict(self, rowset, colset):
        return Rect(tuple(x for x in self.rows if x in rowset),
                    tuple(x for x in self.cols if x in colset),
                    self.weight, self.route)


def dyadic(n, l, r):
    def visit(a, b):
        if a >= r or b <= l:
            return
        if l <= a and b <= r:
            yield (a, b)
        else:
            yield from visit(a, (a+b)//2)
            yield from visit((a+b)//2, b)
    yield from visit(0, n)


def rectangles(faces, distance, route=None, check=False):
    """Lists in the same angular direction for both circles of an annulus.

    The last label coordinate is the signed cut count from a fixed ray.
    """
    result = []

    def push(rows, cols):
        if rows and cols:
            rect = Rect(tuple(rows), tuple(cols), distance, route)
            if check:
                rect.check()
            result.append(rect)

    def same_face(vertices):
        if len(vertices) <= 1:
            return
        k = len(vertices)//2
        left, right = vertices[:k], vertices[k:]
        push(left, right[::-1])
        push(right, left[::-1])
        same_face(left)
        same_face(right)

    for i, src in enumerate(faces):
        same_face(src)
        for j, dst in enumerate(faces):
            if i == j or not src or not dst:
                continue
            buckets = {}
            for u in src:
                first = distance(u, dst[0])[-1]
                last = distance(u, dst[-1])[-1]
                assert first == last or first == last+1, (u, dst, first, last)
                split = lower(len(dst), lambda x: distance(u, dst[x])[-1] < first)
                for a, b, w in [(0, split, first), (split, len(dst), last)]:
                    if check:
                        assert all(distance(u, v)[-1] == w for v in dst[a:b])
                    for start, end in dyadic(len(dst), a, b):
                        buckets.setdefault((start, end, w), []).append(u)
            assert len({w for _, _, w in buckets}) <= 3
            for (start, end, _), rs in buckets.items():
                push(rs, dst[start:end])

    if check:
        all_v = {v for face in faces for v in face}
        covered = [(u, v) for r in result for u in r.rows for v in r.cols]
        assert set(covered) == {(u, v) for u in all_v for v in all_v if u != v}
        assert len(covered) == len(set(covered))
    return result


class ActiveRows:
    """Row offsets and interval minima of a Monge rectangle by switching columns."""
    def __init__(self, rect, all_active=False, transpose=False):
        rs, cs = (rect.cols, rect.rows) if transpose else (rect.rows, rect.cols)
        self.rows, self.cols = rs, cs
        self.ri = {v: i for i, v in enumerate(rs)}
        self.ci = {v: i for i, v in enumerate(cs)}
        self.entry = (lambda u, v: rect.weight(v, u)) if transpose else rect.weight
        self.n, self.m = len(rs), len(cs)
        self.base = 1 << (self.n-1).bit_length()
        self.split = [0]*self.base
        self.key = [INF]*self.base
        if all_active:
            self.key[:self.n] = [ZERO]*self.n
            for node in range(self.base-1, 0, -1):
                self.repair(node)

    def best(self, node, j):
        while node < self.base:
            node = node*2 + (j >= self.split[node])
        i = node-self.base
        if self.key[i] == INF:
            return INF, self.n
        return add(self.key[i], self.entry(self.rows[i], self.cols[j])), i

    def query(self, j, start=0, end=None):
        if end is None:
            end = self.n
        a, b = start+self.base, end+self.base
        out = (INF, self.n)
        while a < b:
            if a & 1:
                out = min(out, self.best(a, j))
                a += 1
            if b & 1:
                b -= 1
                out = min(out, self.best(b, j))
            a, b = a//2, b//2
        return out

    def repair(self, node):
        self.split[node] = lower(self.m, lambda j:
                                 self.best(node*2+1, j) < self.best(node*2, j))

    def put(self, i, key):
        self.key[i] = key
        node = (self.base+i)//2
        while node:
            self.repair(node)
            node //= 2


@dataclass
class Record:
    a: int
    b: int
    owner: int
    live: bool = True


class MongeHeap:
    def __init__(self, r, enqueue):
        self.r = r
        self.active = ActiveRows(r)
        self.available = ActiveRows(r, True, True)
        self.enqueue = enqueue
        self.spans = []

    def location(self, j):
        return bisect_right(self.spans, j, key=lambda x: x.a)-1

    def offer(self, span):
        c, j = self.available.query(span.owner, span.a, span.b)
        if c != INF:
            self.enqueue(add(self.active.key[span.owner], c), self.r.cols[j],
                         (self.r.rows[span.owner], self.r), span)

    def settle_column(self, v):
        j = self.available.ri[v]
        self.available.put(j, INF)
        if self.spans:
            k = self.location(j)
            old = self.spans[k]
            old.live = False
            self.spans[k] = Record(old.a, old.b, old.owner)
            self.offer(self.spans[k])

    def settle_row(self, u, du):
        a = self.active
        i = a.ri[u]

        def new(j):
            return (add(du, self.r.weight(u, self.r.cols[j])), i)

        left = lower(a.m, lambda j: new(j) < a.query(j, 0, i))
        right = lower(a.m, lambda j: new(j) > a.query(j, i+1, a.n))
        a.put(i, du)
        if left >= right:
            return
        changes = []
        if self.spans:
            x, y = self.location(left), self.location(right-1)
            lrec, rrec = self.spans[x], self.spans[y]
            if lrec.a < left:
                changes.append(Record(lrec.a, left, lrec.owner))
            changes.append(Record(left, right, i))
            if rrec.b > right:
                changes.append(Record(right, rrec.b, rrec.owner))
            for rec in self.spans[x:y+1]:
                rec.live = False
            self.spans[x:y+1] = changes
        else:
            assert (left, right) == (0, a.m)
            changes.append(Record(left, right, i))
            self.spans = changes
        for span in changes:
            self.offer(span)


def search(rects, seeds, want_paths=False, predecessors=None):
    """FR on a union of Monge rectangles with arbitrary seeds and sink rows."""
    queue = []
    serial = count()

    def enqueue(key, v, pred=None, span=None):
        if key < INF:
            heappush(queue, (key, next(serial), v, pred, span))

    incoming, outgoing = {}, {}
    for r in rects:
        if not r.rows or not r.cols:
            continue
        heap = MongeHeap(r, enqueue)
        for v in r.cols:
            incoming.setdefault(v, []).append(heap)
        for v in r.rows:
            outgoing.setdefault(v, []).append(heap)
    for v, value in seeds.items():
        enqueue(value, v)
    dist, paths = {}, {}
    while queue:
        d, _, v, pred, token = heappop(queue)
        if v in dist or (token is not None and not token.live):
            continue
        dist[v] = d
        if predecessors is not None:
            predecessors[v] = pred
        if want_paths:
            if pred is None:
                paths[v] = (v,)
            else:
                u, r = pred
                paths[v] = paths[u] + r.route(u, v)[1:]
        for heap in incoming.get(v, ()):
            heap.settle_column(v)
        for heap in outgoing.get(v, ()):
            heap.settle_row(v, d)
    return (dist, paths) if want_paths else dist


class Difference:
    """Range-minimum/maximum tree of pairwise site differences."""
    def __init__(self, items):
        self.n = len(items)
        self.bound = {}

        def build(a, b):
            if a+1 == b:
                pair = items[a], items[a]
            else:
                left = build(a, (a+b)//2)
                right = build((a+b)//2, b)
                pair = min(left[0], right[0]), max(left[1], right[1])
            self.bound[a, b] = pair
            return pair
        build(0, self.n)

    def winners(self, start, end, diff, i, j):
        # Stable ties favor i, which has the smaller index.
        def visit(a, b):
            if b <= start or end <= a:
                return
            low, high = self.bound[a, b]
            if high <= diff or low > diff:
                yield max(start, a), i if high <= diff else j
            else:
                yield from visit(a, (a+b)//2)
                yield from visit((a+b)//2, b)
        return visit(0, self.n)


class SiteTables:
    """Build an envelope per shift vector, sharing one set of difference trees."""
    def __init__(self, table, check=False):
        self.table = table  # one list per site in terminal order
        self.num = len(table)
        assert self.num
        self.n = len(table[0])
        self.check = check
        self.pairs = {}
        for i in range(self.num):
            for j in range(i+1, self.num):
                row = [sub(a, b) for a, b in zip(table[i], table[j])]
                self.pairs[i, j] = Difference(row)
                if check:
                    for x in set(row):
                        wins = [v <= x for v in row]
                        switches = sum(w != wins[k-1] for k, w in enumerate(wins))
                        assert switches <= 2, (i, j, row, x)

    def envelope(self, shifts):
        def merge(start, end):
            if start+1 == end:
                return [(0, start)] if shifts[start] != INF else []
            mid = (start+end)//2
            left, right = merge(start, mid), merge(mid, end)
            if not left or not right:
                return left or right
            x, y, a = 0, 0, 0
            out = []
            while a < self.n:
                b = min(left[x+1][0] if x+1 < len(left) else self.n,
                        right[y+1][0] if y+1 < len(right) else self.n)
                i, j = left[x][1], right[y][1]
                tree = self.pairs[i, j]
                for pos, site in tree.winners(a, b, sub(shifts[j], shifts[i]), i, j):
                    if not out or site != out[-1][1]:
                        out.append((pos, site))
                a = b
                if x+1 < len(left) and left[x+1][0] == b:
                    x += 1
                if y+1 < len(right) and right[y+1][0] == b:
                    y += 1
            assert len(out) <= 2*(end-start)-1
            return out

        word = merge(0, self.num)

        def evaluate(position):
            site = word[bisect_right(word, (position, self.num))-1][1]
            value = add(shifts[site], self.table[site][position])
            if self.check:
                assert (value, site) == min((add(x, self.table[k][position]), k)
                                            for k, x in enumerate(shifts))
            return value

        return evaluate
