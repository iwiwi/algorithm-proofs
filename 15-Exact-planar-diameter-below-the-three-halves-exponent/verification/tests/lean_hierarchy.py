"""Validate the rotations, corner flags and overlap of actual Lean cuts."""

from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from random import Random
from subprocess import run

from lean_separator import LEAN, case


class Map:
    def __init__(self, data, graph):
        self.n, self.h, self.f, self.p = (next(data) for _ in range(4))
        self.rot, self.face, self.ports = {}, {}, set()
        self.vertices = set()
        self.ordinary = set()
        self.holes = set()
        self.stars = defaultdict(set)
        for _ in range(self.h):
            d, rot, face, hot = (next(data) for _ in range(4))
            assert d not in self.rot
            self.rot[d], self.face[d] = rot, face
            self.vertices.add(graph[d][0])
            self.stars[graph[d][0]].add(d)
            if hot:
                self.ports.add(d)
        ds = set(self.rot)
        self.marked = {graph[d][0] for d in self.ports}
        assert len(self.ports) == self.p
        assert len(self.vertices) == self.n
        assert ds == set(self.rot.values()) == {graph[d][1] for d in ds}
        assert self.n + self.f == self.h // 2 + 2
        seen = set()
        for d in self.rot:
            e = graph[d][2]
            while e not in self.rot:
                e = graph[e][2]
            assert e == self.rot[d]
            if d in seen:
                continue
            f, e, around = self.face[d], d, []
            assert f not in self.holes and f not in self.ordinary
            while e not in seen:
                seen.add(e)
                around.append(e)
                assert self.face[e] == f and (d in self.ports) == (e in self.ports)
                e = self.rot[graph[e][1]]
            assert e == d
            if d in self.ports:
                self.holes.add(f)
            else:
                assert len(around) == 3
                assert len({graph[e][3] for e in around}) == 1
                self.ordinary.add(f)
        assert self.holes | self.ordinary == set(range(self.f))
        for x, star in self.stars.items():
            d = next(iter(star))
            e, around = d, set()
            while e not in around:
                around.add(e)
                e = self.rot[e]
            assert e == d and around == star
        self.triangles = {graph[d][3] for d in ds - self.ports}
        assert len(self.triangles) == len(self.ordinary)


def tree(data, graph, totals):
    step = next(data)
    m = Map(data, graph)
    totals['nodes'] += 1
    totals['holes'] += len(m.holes)
    totals['marked'] += m.p
    totals['repeat'] += m.p - len(m.marked)
    if step:
        totals['size' if step == 1 else 'ports'] += 1
        u, v = tree(data, graph, totals), tree(data, graph, totals)
        assert m.rot.keys() == u.rot.keys() | v.rot.keys()
        assert m.vertices == u.vertices | v.vertices
        assert m.triangles == u.triangles | v.triangles
        assert not u.triangles & v.triangles
        side = 2 ** ((m.h.bit_length() + 1) // 2)
        jump = 40 * side + 2
        assert u.h + v.h <= m.h + 2 * jump
        assert u.p + v.p <= m.p + 2 * jump
        for l, r in [(u, v), (v, u)]:
            assert (r.vertices | m.marked) & l.vertices <= l.marked
            assert len(l.holes) <= len(m.holes) + 1
            assert m.ports & set(l.rot) <= l.ports
            if step == 1:
                assert 12 * l.h <= 11 * m.h + 12 + 12 * jump
            else:
                assert 12 * l.p <= 11 * m.p + 12 + 12 * jump
    return m


def problem(rng, i):
    text, _ = case(rng, i + 4)
    values = list(map(int, text.split()))
    n, h, f, _ = values[:4]
    graph = [values[j:j+4] for j in range(4, 4*h+4, 4)]
    adj = [[] for _ in range(n)]
    for x, rev, *_ in graph:
        adj[x].append(graph[rev][0])
    q, heights = deque([0]), {0: 0}
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in heights:
                heights[y] = heights[x] + 1
                q.append(y)
    levels = [heights[i] for i in range(n)]
    return ' '.join(map(str, values[:-f] + levels + [3 + i % 2])), graph


def main():
    p = ArgumentParser()
    p.add_argument('--cases', type=int, default=36)
    p.add_argument('--seed', type=int, default=46531)
    args = p.parse_args()
    rng = Random(args.seed)
    items = [problem(rng, i) for i in range(args.cases)]
    proc = run(['lake', 'env', 'lean', '--run', '../verification/hierarchy.lean'],
               cwd=LEAN, text=True, input='\n'.join(x for x, _ in items) + '\n',
               capture_output=True)
    if proc.returncode:
        raise RuntimeError(proc.stderr + proc.stdout[-1000:])
    rows, totals = proc.stdout.splitlines(), Counter()
    assert len(items) == len(rows)
    for line, (_, graph) in zip(rows, items):
        data = iter(map(int, line.split()))
        assert next(data) > 0
        children = [Map(data, graph) for _ in range(next(data))]
        root = tree(data, graph, totals)
        assert not root.ports and root.h == len(graph)
        assert set().union(*(set(x.rot) for x in children)) == set(root.rot)
        assert set().union(*(x.triangles for x in children)) == root.triangles
        assert next(data, None) is None
    print('lean_hierarchy.py passed', len(items), 'spheres', dict(totals))


if __name__ == '__main__':
    main()
