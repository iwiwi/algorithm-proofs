"""Small plane instances with an explicit disk embedding and distance references."""

from collections import deque
from heapq import heappop, heappush
from itertools import pairwise

INF = 10**15


def cycle(items):
    return pairwise([*items, items[0]])


def edge(a, b):
    return (a, b) if a < b else (b, a)


def edges(faces):
    return {edge(a, b) for face in faces for a, b in cycle(face)}


def graph(vertices, arcs):
    g = {v: {} for v in vertices}
    for (a, b), c in arcs.items():
        g[a][b] = min(c, g[a].get(b, INF))
    return g


def shortest(g, start):
    """Nonnegative lengths. Parents form a tree for positive lengths."""
    dist = {v: INF for v in g}
    dist[start] = 0
    parent = {}
    heap = [(0, start)]
    while heap:
        d, v = heappop(heap)
        if dist[v] != d:
            continue
        for w, c in g[v].items():
            if d + c == dist[w] and w in parent:
                parent[w] = min(parent[w], v)
            elif d + c < dist[w]:
                dist[w] = d + c
                parent[w] = v
                heappush(heap, (dist[w], w))
    return dist, parent


def floyd(g):
    d = {u: {v: 0 if v == u else g[u].get(v, INF) for v in g} for u in g}
    for k in g:
        for i in g:
            for j in g:
                d[i][j] = min(d[i][j], d[i][k] + d[k][j])
    return d


def bfs(g):
    d = {}
    for s in g:
        d[s] = {v: INF for v in g}
        d[s][s] = 0
        queue = deque([s])
        while queue:
            u = queue.popleft()
            for v, w in g[u].items():
                assert w == 1
                if d[s][v] == INF:
                    d[s][v] = d[s][u] + 1
                    queue.append(v)
    return d


def disk(rng, ring, first, count, flips):
    """Cone, stellate and flip. All listed triangles have the same orientation."""
    faces = [(a, b, first) for a, b in cycle(ring)]
    for x in range(first + 1, first + count):
        face = faces.pop(rng.randrange(len(faces)))
        faces.extend((a, b, x) for a, b in cycle(face))
    for _ in range(flips):
        opposite = {(a, b): c for f in faces for a, b, c in
                    (f, f[1:] + f[:1], f[2:] + f[:2])}
        a, b = rng.choice(list(opposite))
        if (b, a) not in opposite:
            continue
        c, d = opposite[a, b], opposite[b, a]
        if (c, d) in opposite or (d, c) in opposite:
            continue
        faces = [f for f in faces if a not in f or b not in f]
        faces.extend(((c, a, d), (d, b, c)))
    return faces


def instance(rng, b, n1, n2, kind):
    ring = list(range(b))
    inside = list(range(b, b + n1))
    outside = list(range(b + n1, b + n1 + n2))
    f = disk(rng, ring, inside[0], n1, b + 2 * n1)
    # Do not join the same chord in both disks.
    other = [(a, c, outside[0]) for a, c in cycle(ring[::-1])]
    for x in outside[1:]:
        face = other.pop(rng.randrange(len(other)))
        other.extend((a, c, x) for a, c in cycle(face))
    weights = {}
    for a, c in sorted(edges(f + other)):
        weights[a, c] = 1 if kind == 'unit' else rng.randint(1, 14)
        weights[c, a] = rng.randint(1, 14) if kind == 'asymmetric' else weights[a, c]

    def make(vertices, faces):
        es = edges(faces)
        return graph(vertices, {e: w for e, w in weights.items() if edge(*e) in es})

    return ring, inside, outside, f, other, make(ring + inside, f), make(
        ring + outside, other), graph(ring + inside + outside, weights)


def cliques(g, holes):
    """Each tuple lists one disk, its port copies, and their projection."""
    result = {u: nbr.copy() for u, nbr in g.items()}
    for disk_graph, ports, projection in holes:
        for p in ports:
            d, _ = shortest(disk_graph, p)
            u = projection[p]
            for q in ports:
                v = projection[q]
                if u != v and d[q] < result[u].get(v, INF):
                    result[u][v] = d[q]
    return result


def split_into(items, width):
    return [items[i:i + width] for i in range(0, len(items), width)]


def leaf(g, subpieces):
    """Test tiny-piece aggregation on an exact exterior-augmented graph."""
    best = {u: 0 for u in g}
    rev = graph(g, {(v, u): w for u in g for v, w in g[u].items()})
    for local, ports in subpieces:
        prefix = {p: shortest(rev, p)[0] for p in ports}
        suffix = {x: shortest(local, x)[0] for x in local}
        answer = {}
        for u in g:
            if u in local:
                value = max(min([suffix[u][x]] + [prefix[p][u] + suffix[p][x]
                                                   for p in ports]) for x in local)
            else:
                base = prefix[ports[0]][u]
                key = tuple(prefix[p][u] - base for p in ports)
                if key not in answer:
                    answer[key] = max(min(a + suffix[p][x] for p, a in zip(ports, key))
                                      for x in local)
                value = base + answer[key]
            best[u] = max(best[u], value)
    return best
