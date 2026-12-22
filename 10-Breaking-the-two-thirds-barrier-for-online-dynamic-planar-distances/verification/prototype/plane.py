"""Finite embedded maps for falsification tests. All points have integral coordinates."""
from collections import defaultdict
from dataclasses import dataclass
from functools import cmp_to_key
from heapq import heappop, heappush
from .ordered import ZERO, INF, Rect, add, rectangles, search

def half(v):
    return 0 if v[1] > 0 or (v[1] == 0 and v[0] >= 0) else 1


def cmp_ray(a, b):
    if half(a) != half(b):
        return half(a)-half(b)
    return a[1]*b[0] - a[0]*b[1]


def cyclic(a, b, c):
    """Whether the CCW order starting at a is b,c, for distinct rays."""
    abc = cmp_ray(a, b), cmp_ray(b, c), cmp_ray(c, a)
    assert 0 not in abc, (a, b, c)
    return sum(x < 0 for x in abc) == 2


def vec(a, b):
    return b[0]-a[0], b[1]-a[1]


def key(e):
    return min(e), max(e)


def edges(path):
    return zip(path, path[1:])


@dataclass
class Face:
    verts: tuple
    rays: dict  # source stub direction into this face
    outer: bool = True

    def source_order(self):
        return self.verts if self.outer else self.verts[::-1]


@dataclass
class Layout:
    coords: dict
    faces: list
    cells: list  # (ports in cyclic order, undirected edges)
    owner: dict
    wind_center: tuple = None

    def lift(self, weights, u, v):
        dummy = (u, v) not in weights
        (x, y), (X, Y) = self.coords[u], self.coords[v]
        wind = 0
        if self.wind_center is not None:
            # Center is represented in units of 1/3. Cut is the ray to the right.
            cx, cy = self.wind_center
            a, b = 3*x-cx, 3*y-cy
            c, d = 3*X-cx, 3*Y-cy
            if b < 0 < d and a*d-b*c > 0:
                wind = 1
            if d < 0 < b and a*d-b*c < 0:
                wind = -1
        return int(dummy), weights.get((u, v), 0), 1, x*Y-X*y, wind


def angular(points, vertices, center3, outer=True):
    """A convex boundary, starting just after the zero-angle ray."""
    def ray(v):
        x, y = points[v]
        return 3*x-center3[0], 3*y-center3[1]

    arr = sorted(vertices, key=cmp_to_key(lambda u, v: cmp_ray(ray(u), ray(v))))
    rays = {v: ray(v) if outer else tuple(-a for a in ray(v)) for v in arr}
    return Face(tuple(arr), rays, outer)


def grid(w, h, cell_w, cell_h, hole=None, diagonal=False):
    """Vertices (x,y) for 0 ≤ x ≤ w, 0 ≤ y ≤ h. Hole aligns to cell walls."""
    width = w+1

    def v(x, y):
        return y*width+x

    points = {}
    wall = set()
    outer = set()
    if hole:
        l, b, r, t = hole
        assert 0 < l < r < w and 0 < b < t < h
        assert not (l % cell_w or r % cell_w or b % cell_h or t % cell_h)
        center = (3*((l+r)//2)+1, 3*((b+t)//2)+1)
    else:
        center = (3*(w//2)+1, 3*(h//2)+1)

    for x in range(w+1):
        for y in range(h+1):
            if hole and l < x < r and b < y < t:
                continue
            i = v(x, y)
            points[i] = (x, y)
            if x in (0, w) or y in (0, h):
                outer.add(i)
            if hole and l <= x <= r and b <= y <= t:
                wall.add(i)
    faces = [angular(points, outer, center)]
    if wall:
        faces.append(angular(points, wall, center, False))

    cells, owner = [], {}
    for x0 in range(0, w, cell_w):
        for y0 in range(0, h, cell_h):
            if hole and l <= x0 < r and b <= y0 < t:
                continue
            x1 = min(w, x0+cell_w)
            y1 = min(h, y0+cell_h)
            ports, darts = set(), set()
            for x in range(x0, x1+1):
                for y in range(y0, y1+1):
                    i = v(x, y)
                    if x in (x0, x1) or y in (y0, y1):
                        ports.add(i)
                    if x < x1:
                        darts.add(key((i, v(x+1, y))))
                    if y < y1:
                        darts.add(key((i, v(x, y+1))))
                    if diagonal and x < x1 and y < y1:
                        if (x+y) % 2:
                            darts.add(key((v(x+1, y), v(x, y+1))))
                        else:
                            darts.add(key((i, v(x+1, y+1))))
            for e in darts:
                owner.setdefault(e, len(cells))
            ring = angular(points, ports, (3*((x0+x1)//2)+1, 3*((y0+y1)//2)+1))
            cells.append((ring.verts, sorted(darts)))
    return Layout(points, faces, cells, owner, center if hole else None)


def wheel(m):
    """A high-incidence center, one triangle per cell, strictly convex rim."""
    points = {i: (i*3, 3*i*i) for i in range(m)}
    center = tuple(sum(p[d] for p in points.values())//m for d in range(2))
    points[m] = center
    rim = angular(points, range(m), tuple(3*x for x in center))
    cells, owner = [], {}
    for i in range(m):
        j = (i+1) % m
        dartset = [key((i, j)), (i, m), (j, m)]
        for e in dartset:
            owner.setdefault(e, i)
        cells.append(((i, j, m), dartset))
    return Layout(points, [rim], cells, owner)


def enumerated_dijkstra(adj, root):
    """Static routine for preprocessing only. Distances carry full original walks."""
    dist = {}
    paths = {}
    q = [(ZERO, root, (root,))]
    while q:
        d, v, vertices = heappop(q)
        if v in dist:
            continue
        dist[v] = d
        paths[v] = vertices
        for w, c in adj[v]:
            if w not in dist:
                heappush(q, (add(d, c), w, vertices+(w,)))
    return dist, paths


class Cell:
    def __init__(self, layout, idx, weights, check=False, penalty=()):
        self.ports, self.darts = layout.cells[idx]
        self.adj = defaultdict(list)
        for u, v in self.darts:
            actual = weights if layout.owner[u, v] == idx else {}
            for a, b in [(u, v), (v, u)]:
                d = layout.lift(actual, a, b)
                if (a, b) in penalty and (a, b) in actual:
                    # Tie penalty before hop count. A shortest simple path
                    # uses fewer hops than the total vertex count.
                    d = (d[0], d[1], d[2]+len(layout.coords), d[3], d[4])
                self.adj[a].append((b, d))
        self.paths, self.labels = {}, {}
        for v in self.ports:
            self.labels[v], self.paths[v] = enumerated_dijkstra(self.adj, v)
        self.rects = rectangles([self.ports], lambda a, b: self.labels[a][b],
                                lambda a, b: self.paths[a][b], check)

    def open(self):
        return [Rect((v,), (w,), lambda _v, _w, val=d: val, lambda a, b: (a, b))
                for v, row in self.adj.items() for w, d in row]


class Region:
    """Union of static DDGs. Unowned darts keep only their artificial direction."""
    def __init__(self, layout, weights, check=False):
        self.layout = layout
        self.weights = dict(weights)
        self.check = check
        self.cells = [Cell(layout, i, weights, check) for i in range(len(layout.cells))]
        self.ports = sorted({v for c in self.cells for v in c.ports})
        self.mult = {v: 1+sum(v in c.ports for c in self.cells) for v in self.ports}
        self.rects = [r for c in self.cells for r in c.rects]
        self.interiors = {v: i for i, c in enumerate(self.cells) for v in c.adj
                          if v not in self.mult}
        assert set(v for f in layout.faces for v in f.verts) <= set(self.ports)

    def update(self, e, value, penalty=False, counted=()):
        if value is None:
            self.weights.pop(e, None)
        else:
            self.weights[e] = value
        idx = self.layout.owner[key(e)]
        self.cells[idx] = Cell(self.layout, idx, self.weights, self.check, (e,) if penalty else counted)
        self.rects = [r for c in self.cells for r in c.rects]
        return idx

    def opened(self, terminals):
        ids = {self.interiors[v] for v in terminals if v in self.interiors}
        return [r for i, c in enumerate(self.cells)
                for r in (c.open() if i in ids else c.rects)]

    def distances(self, s, reverse=False, paths=False):
        rects = self.opened([s])
        if reverse:
            assert not paths
            rects = [Rect(r.cols, r.rows, lambda u, v, r=r: r.weight(v, u))
                     for r in rects]
        return search(rects, {s: ZERO}, paths)
