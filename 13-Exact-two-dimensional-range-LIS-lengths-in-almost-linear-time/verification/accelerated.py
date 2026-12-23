"""Independent checks of acceleration on top of the ordinary guide builder.

The test catalog sorts explicit bit tuples. This makes its comparison oracle
independent of the clipped tree descent used to build ranks in Lean.
"""

from functools import lru_cache

from guide import Index


def direction(left, right):
    return int(left > right) - int(left < right)


class Ranks:
    """One catalog per right history. No entries are created on a query."""

    def __init__(self, p, roots, stride, stats):
        self.rank = {}
        self.children = {}
        self.stride = stride
        self.stats = stats

        @lru_cache(None)
        def bits(v):
            if p.left[v] is None:
                return (p.mass[v],)
            return bits(p.left[v]) + bits(p.right[v])

        def parts(v, steps):
            if not steps:
                yield v
            else:
                yield from parts(p.left[v], steps-1)
                yield from parts(p.right[v], steps-1)

        height = p.height
        while True:
            layer = set(roots)
            stats["ranked_strings"] += len(layer)
            count = 1 << min(height, stride)
            width = (1 << height) // count
            for i in range(count):
                for j in range(i+1, count+1):
                    a, b = i*width, j*width
                    keys = {v: bits(v)[a:b] for v in layer}
                    order = {s: r for r, s in enumerate(sorted(set(keys.values())))}
                    for v in layer:
                        self.rank[v, a, b] = order[keys[v]]
                    stats["rank_entries"] += len(layer)
            if width == 1:
                break
            roots = []
            for v in layer:
                self.children[v] = tuple(parts(v, stride))
                roots.extend(self.children[v])
            height -= stride
        bits.cache_clear()

    def compare(self, x, y, start, stop, width):
        self.stats["rank_comparisons"] += 1
        if start == stop:
            return 0
        unit = max(1, width >> self.stride)
        if unit == 1 or (start == 0 and stop == width):
            return direction(self.rank[x, start, stop], self.rank[y, start, stop])

        def child(i, a, b):
            return self.compare(self.children[x][i], self.children[y][i],
                                a - i*unit, b - i*unit, unit)

        first, last = start//unit, (stop-1)//unit
        if first == last:
            return child(first, start, stop)
        a, b = (first+1)*unit, last*unit
        prefix = child(first, start, a)
        if prefix:
            return prefix
        if a < b:
            middle = direction(self.rank[x, a, b], self.rank[y, a, b])
            if middle:
                return middle
        return child(last, b, stop)


class Accelerated(Index):
    def __init__(self, word, debug=False, star=False):
        super().__init__(word, "star" if star else "wide", debug)
        self.cells = {}
        self.bands = {}
        self.books = {}
        roots = {}
        for left, right in self.history.values():
            self.enumerate_bands(left)
            roots[right] = self.enumerate_bands(right)
            roots[right].update((self.p.ones[-1], self.p.zero))
        for (right, _, _, _), (solver, _) in self.tables.items():
            self.prepare_cells(solver[1], roots[right])
        for right, profiles in roots.items():
            self.books[right] = Ranks(self.p, profiles, self.span, self.stats)
        self.stats["cells"] += len(self.cells)

    def enumerate_bands(self, history):
        roots, visited = set(), set()

        def visit(node, height):
            if node is None or id(node) in visited:
                return
            visited.add(id(node))
            steps = min(height, self.span)
            for path in range(1 << steps):
                v, acc = node, self.p.zero
                for bit in reversed(range(steps)):
                    if v is None:
                        break
                    if (path >> bit) & 1:
                        v = v[2]
                    else:
                        acc = self.p.splice(history.summary(v[2]), acc)
                        v = v[1]
                if height == steps:
                    acc = self.p.splice(history.summary(v), acc)
                    v = None
                self.bands[id(node), height, path] = acc, v
                roots.add(acc)
            if height:
                visit(node[1], height-1)
                visit(node[2], height-1)

        for v in history.roots:
            visit(v, self.h)
        return roots

    def groups(self, node, offset):
        height = self.h
        while node is not None:
            below = max(0, height-self.span)
            path, offset = divmod(offset, 1 << below)
            profile, node = self.bands[id(node), height, path]
            yield profile
            height = below

    def prepare_cells(self, tree, roots):
        endpoints = {tree.first, tree.stop}
        if tree.children:
            for child in tree.children:
                endpoints.update(self.prepare_cells(child, roots))
        elif tree.witness:
            roots.add(tree.witness[1])

        def store(a, size):
            t = tree
            while t.children:
                left, right = t.children
                if a < right.first < a+size or a < right.stop < a+size:
                    t = None
                    break
                t = right if right.active(a) else left
            self.cells[id(tree), a, size] = t

        store(0, self.n)
        for point in endpoints:
            if point < self.n:
                for height in range(self.h+1):
                    w = 1 << height
                    a = point//w*w
                    unit = max(1, w >> self.span)
                    for start in range(a, a+w, unit):
                        store(start, unit)
        if self.debug:
            for x in range(tree.first, tree.stop):
                t = tree
                while t.children:
                    left, right = t.children
                    t = right if right.active(x) else left
                assert self.terminal(tree, x) is t
        return endpoints

    def terminal(self, tree, x):
        width = self.n
        while True:
            leaf = self.cells[id(tree), x//width*width, width]
            if leaf is not None:
                assert leaf.active(x)
                return leaf
            assert width > 1
            width = max(1, width >> self.span)

    def first_difference(self, u, v):
        if u == v:
            return self.n
        pos, step = 0, self.n
        while step > 1:
            step //= 2
            if self.p.left[u] == self.p.left[v]:
                pos += step
                u, v = self.p.right[u], self.p.right[v]
            else:
                u, v = self.p.left[u], self.p.left[v]
        return pos

    def right_profile(self, history, x, y):
        bands = list(self.groups(history.roots[x], y))
        f = bands.pop() if bands else self.p.zero
        patches = [(0, self.p.ones[-1]), (y, f)]
        while bands:
            g = bands.pop()
            new = self.p.splice(f, g)
            cut = self.first_difference(f, new)
            assert cut >= y
            patches.append((cut, g))
            f = new
        padded = self.p.fill(f, y, self.h)
        assert padded == history.right(x, y)
        return padded, patches

    def compare_stack(self, book, future, patches, start):
        def compare(top, stop):
            cut, profile = patches[top]
            if start < cut:
                outcome = compare(top-1, min(stop, cut))
                if outcome or stop <= cut:
                    return outcome
            return book.compare(future, profile, max(start, cut), stop, self.n)

        return compare(len(patches)-1, self.n)

    def ask(self, q):
        lo, hi, a, b = q
        lo, a = lo-1, a-1
        l, r = 0, self.n
        while True:
            half = (l+r+1)//2
            m = min(half, len(self.word))
            if lo < m <= hi:
                break
            if lo >= m:
                l = half
            else:
                r = half
        left, right = self.history[l, r]
        x, y = hi-m, self.n-b
        g, patches = self.right_profile(right, x, y)

        def solve(solver, score):
            if type(solver) is int:
                return solver
            backup, t = solver
            while t.children:
                earlier, later = t.children
                if not earlier.active(x):
                    t = later
                    continue
                edge = self.terminal(earlier, x)
                site, future = edge.witness
                start = self.n-1-site
                side = self.compare_stack(self.books[right], future, patches, start)
                assert side == self.p.compare(future, g, start, self.n)
                if side < 0:
                    t = earlier
                else:
                    t, backup = later, edge.smaller
            first = solve(backup, score)
            last = solve(t.smaller, score)
            assert first <= last
            return first if score(first) >= score(last) else last

        best = self.p.prefix(g, self.n-a, self.n)-y
        for f in self.groups(left.roots[m-lo], a):
            if f == self.p.zero:
                continue

            def score(i):
                return self.price(f, 0, self.n, g, i)

            winner = solve(self.tables[right, f, 0, self.n][0], score)
            best = max(best, score(winner)-self.n-y)
        self.stats["questions"] += 1
        self.stats["empty"] += best == 0
        return best
