"""Compare actual cut maps, disk distances and closed graphs with Floyd."""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from random import Random
from subprocess import run

from lean_hierarchy import Map, problem
from lean_separator import LEAN
from planar import bfs, floyd, INF


def insert(g, u, v, c):
    g[u][v] = min(g[u].get(v, INF), c)


def instance(rng, i, limit, rows, max_row_size=None):
    text, darts = problem(rng, i)
    args = list(map(int, text.split()))
    n = args[0]
    adj = defaultdict(set)
    for x, rev, *_ in darts:
        adj[x].add(darts[rev][0])
    keep = {rng.randrange(n)}
    want = (n, n, (2*n+1)//3, 1+n//5)[i % 4]
    while len(keep) < want:
        keep.add(rng.choice(sorted(set().union(*(adj[v] for v in keep)) - keep)))
    g = {v: {} for v in keep}
    lengths = []
    for x, rev, *_ in darts:
        y = darts[rev][0]
        if x in keep and y in keep:
            cost = 1 if i % 4 == 0 else rng.randrange(limit+1)
            insert(g, y, x, cost)
        else:
            cost = 100*n + rng.randrange(25)
        lengths.append(cost)
    d = bfs(g) if i % 4 == 0 else floyd(g)
    args[-1] = 1 + i % 3
    args += [int(v in keep) for v in range(n)] + lengths
    rows = bool(rows and (max_row_size is None or n <= max_row_size))
    args.append((2 if i % 4 == 0 else limit+1) if rows else 0)
    # Generate the label data independently of the random graph sequence.
    labels = Random(9121*i+137*n+len(darts))
    colors = [labels.randrange(1+i%6) for _ in range(n+len(darts))]
    ask = [colors[0], labels.randrange(1+i%6), labels.randrange(1+i%6), 100000]
    penalty = [0, 3, 20*n*(n+len(darts))][i%3]
    args.extend([*colors, *ask, penalty])
    return ' '.join(map(str, args)), (n, darts, lengths, g, d, rows, colors, ask, penalty)


def check_fans(data, starts, sites, rim, disk, d, totals):
    width, m, build = (next(data) for _ in range(3))
    assert build > 0 and width > 0
    positions = [rim.index(x) for x in sites]
    groups = {}
    for i, p in enumerate(positions):
        groups.setdefault(p // width, []).append(i)
    blocks = list(groups.values())
    assert len(blocks) == m and 1 <= m <= 1 + len(rim)//width
    rows = [[0, (i*i+2*i) % 11, 3 + (i*i+2*i) % 11,
             18 - (3*i+4) % 13] for i in range(len(sites))]
    for block in blocks:
        pats = {tuple(rows[i][x] - rows[block[0]][x] for i in block) for x in range(4)}
        assert next(data) == len(pats)
    first = [0] + [positions[block[0]] for block in blocks[1:]]
    totals['fans'] += 1
    totals['blocks'] += m
    totals['one'] += m == 1
    totals['two'] += m == 2
    totals['many'] += m >= 3
    for x in range(4):
        cost, length = next(data), next(data)
        got = [(next(data), next(data)) for _ in range(length)]
        assert 0 < cost and length <= 2*m
        dist = {y: [min(rows[i][x] + d[starts + sites[i]][y] for i in block)
                    for block in blocks] for y in disk}
        color = {y: min(range(m), key=a.__getitem__) for y, a in dist.items()}
        pairs = {(color[u], color[v]) for u, nbr in disk.items() for v in nbr}
        for i in range(m):
            j = (i+1) % m
            pairs.add((i, j))
            for t in range(first[i], first[i+1] if j else len(rim)):
                pairs.add((i, color[starts + rim[t]]))
            pairs.add((i, color[starts + rim[first[j]]]))
        want = {(min(i,j), max(i,j)) for i,j in pairs if i != j}
        assert len(got) == len(want) and set(got) == want, (got, want)
        for y, fees in dist.items():
            for i, a in enumerate(fees):
                win = all((a, i) < (fees[j], j) for j in range(m)
                          if (min(i,j), max(i,j)) in want)
                assert win == (color[y] == i)
                totals['cell_tests'] += 1
                totals['ties'] += i != color[y] and a == fees[color[y]]
        totals['diagrams'] += 1
    return rows


def verify(data, n, darts, w, g, dist, rows, colors, ask, penalty, totals):
    m = Map(data, darts)
    totals['patches'] += 1
    work, nv, ne, nf = (next(data) for _ in range(4))
    xs = [next(data) for _ in range(nv)]
    assert work > 0 and nf == len(m.holes)
    assert len(set(xs)) == nv and set(xs) == set(g) & m.vertices
    assert ne <= m.h + nf * m.p ** 2
    closed = {x: {} for x in xs}
    seen = Counter()
    for _ in range(ne):
        x, y, c = (next(data) for _ in range(3))
        insert(closed, x, y, c)
        seen[x, y, c] += 1
    assert floyd(closed) == {x: {y: dist[x][y] for y in xs} for x in xs}
    totals['closed'] += nv * nv
    totals['arcs'] += ne

    def slot(d):
        v = darts[d][0]
        if v not in m.vertices:
            return v
        while d not in m.rot:
            d = darts[d][2]
        return n + d

    opened = {v: {} for v in range(n) if v not in m.vertices}
    opened.update({n+d: {} for d in m.rot})
    prev = {}
    for d, (x, rev, *_) in enumerate(darts):
        y = darts[rev][0]
        if d in m.rot:
            nxt = m.rot[rev]
            prev[nxt] = d
            insert(opened, n + nxt, n + d, w[d])
            insert(opened, n + d, n + nxt, w[rev])
            if x in g and y in g:
                seen[y, x, w[d]] -= 1
        else:
            insert(opened, slot(rev), slot(d), w[d])
    missing = set(g) - set(xs)
    for _ in range(nf):
        f, length, b, v, changes = (next(data) for _ in range(5))
        assert f in m.holes and changes >= 0
        rim = [next(data) for _ in range(length)]
        sites = [next(data) for _ in range(b)]
        vertices = [next(data) for _ in range(v)]
        assert {i for i in m.rot if m.face[i] == f} == set(rim)
        assert rim[1:] + rim[:1] == [prev[e] for e in rim]
        assert sites == [e for e in rim if darts[e][0] in g]
        disk = {x: opened[x] for x in vertices}
        assert len(disk) == v
        assert all(set(a) <= set(disk) for a in disk.values())
        assert {x for x in vertices if x >= n} == {n+i for i in rim}
        d = floyd(disk)
        assert all(val < INF for row in d.values() for val in row.values())
        for i in sites:
            assert [next(data) for _ in vertices] == [d[n+i][y] for y in vertices]
            for j in sites:
                seen[darts[i][0], darts[j][0], d[n+i][n+j]] -= 1
        if sites:
            weights = check_fans(data, n, sites, rim, disk, d, totals)
            if rows:
                cost, book = next(data), next(data)
                assert cost > 0 and book > 0
                for x in vertices:
                    real = (x if x < n else darts[x-n][0]) in g
                    values = [2*d[n+i][x] if real else 0 for i in sites]
                    got = [next(data) for _ in range(2*b+1)]
                    assert got == values + values + [0], (x, got, values)
                    totals['row_entries'] += len(got)
                    totals['root_rows'] += real and x >= n
                    totals['child_rows'] += real and x < n
                s, steps, threshold, prep = (next(data) for _ in range(4))
                assert min(s, steps, threshold, prep) > 0
                totals['heavy_inputs' if threshold == 1 else 'direct_inputs'] += 1
                totals['nonsingleton_micro'] += s > 1
                totals['multistep'] += steps > 1
                targets = [x for x in vertices if (x if x < n else darts[x-n][0]) in g]
                for j in range(4):
                    got, fee = next(data), next(data)
                    assert fee > 0
                    bias = 50*n*(n+len(darts)) if (n+length) % 3 == 0 else 5
                    gain = n*n if (n+length) % 3 == 2 else 1+(n+length) % 3
                    totals['scaled'] += gain != 1
                    scores = [(3*q+2) % 9 - bias + gain *
                              min(weights[i][j] + d[n+e][x] for i, e in enumerate(sites))
                              for q, x in enumerate(targets)]
                    want = max(value - (colors[q] != ask[j])*penalty
                               for q, value in enumerate(scores))
                    totals['empty_label'] += ask[j] not in colors[:len(targets)]
                    totals['penalty_matters'] += want != max(scores)
                    totals['selective'] += want not in {max(scores), max(scores)-penalty}
                    assert got == (2*want if want >= 0 else -2*want-1), (
                        s, steps, threshold, targets, j, want, got)
                    totals['far_queries'] += 1
                    totals['negative_maxima'] += want < 0
        totals['holes'] += 1
        totals['repeats'] += b - len({darts[i][0] for i in sites})
        totals['artificial'] += length - b
        totals['empty'] += not b
        totals['disk_entries'] += v*b
        for y in vertices:
            if y not in g:
                continue
            assert y in missing
            missing.remove(y)
            for x in xs:
                best = min(dist[x][darts[i][0]] + d[n+i][y] for i in sites)
                assert best == dist[x][y]
                totals['last'] += 1
    assert not missing and not any(seen.values())
    for x in xs[:5]:
        assert [next(data) for _ in xs] == [dist[y][x] for y in xs]
        totals['column_entries'] += nv


def main():
    p = ArgumentParser()
    p.add_argument('--executable', help='Prebuilt compact.lean test binary')
    p.add_argument('--cases', type=int, default=36)
    p.add_argument('--seed', type=int, default=154634)
    p.add_argument('--row-cases', type=int, default=8)
    p.add_argument('--max-row-size', type=int, default=22)
    p.add_argument('--max-weight', type=int, default=11)
    args = p.parse_args()
    assert 0 <= args.max_weight <= 25
    rng, totals = Random(args.seed), Counter()
    items = [instance(rng, i, args.max_weight, i < args.row_cases, args.max_row_size) for i in range(args.cases)]
    command = [args.executable] if args.executable else [
        'lake', 'env', 'lean', '--run', '../verification/compact.lean']
    proc = run(command,
               cwd=LEAN, text=True, input='\n'.join(x for x, _ in items) + '\n',
               capture_output=True)
    if proc.returncode:
        raise RuntimeError(proc.stderr + proc.stdout[-1000:])
    rows = proc.stdout.splitlines()
    assert len(items) == len(rows)
    for line, (_, spec) in zip(rows, items):
        data = iter(map(int, line.split()))
        for _ in range(next(data)):
            verify(data, *spec, totals)
        assert next(data, None) is None
    print('lean_compact.py passed', len(items), 'spheres', dict(totals))


if __name__ == '__main__':
    main()
