"""Independent static oracles. No import from the candidate implementation."""

def floyd(vertices, weights):
    """Only the real directed arcs. Missing entries denote unreachable pairs."""
    d = {s: {s: 0} for s in vertices}
    for (s, t), c in weights.items():
        if t not in d[s] or c < d[s][t]:
            d[s][t] = c
    for k, row in d.items():
        for s, out in d.items():
            if s == k or k not in out:
                continue
            dist = out[k]
            for t, end in row.items():
                value = dist+end
                if t not in out or value < out[t]:
                    out[t] = value
    return d


def static_paths(layout, weights, sources):
    """Bellman-Ford on the entire map with artificial directions and area tie-break.

    This additionally audits path-related assertions. It is independent of the
    grouped algorithm, DDGs, candidate labels, and its micrograph partition.
    """
    edges = []
    for a, b in layout.owner:
        for u, v in [(a, b), (b, a)]:
            x, y = layout.coords[u]
            z, t = layout.coords[v]
            area = x*t-z*y
            edges.append((u, v, int((u, v) not in weights), weights.get((u, v), 0), area))
    distances = {}
    paths = {}
    for s in sources:
        parent = {}
        d = {s: (0, 0, 0, 0)}
        for _ in range(len(layout.coords)-1):
            change = False
            for u, v, artificial, value, turn in edges:
                if u not in d:
                    continue
                k, w, h, r = d[u]
                cand = k+artificial, w+value, h+1, r+turn
                if v not in d or cand < d[v]:
                    d[v] = cand
                    parent[v] = u
                    change = True
            if not change:
                break
        assert len(d) == len(layout.coords)
        distances[s] = d
        p = {}
        for v in layout.coords:
            arr = [v]
            while arr[-1] != s:
                arr.append(parent[arr[-1]])
                assert len(arr) <= len(layout.coords)
            p[v] = tuple(reversed(arr))
        paths[s] = p
    return distances, paths
