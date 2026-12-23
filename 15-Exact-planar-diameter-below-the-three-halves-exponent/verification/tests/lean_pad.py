"""Independent rotation, size, cost and distance checks for the Lean padding."""

from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from random import Random
from subprocess import run

from lean_separator import LEAN, case
from planar import bfs, floyd, shortest, INF


def orbits(permutation):
    seen = set()
    for i in range(len(permutation)):
        if i in seen:
            continue
        x, group = i, []
        while x not in seen:
            seen.add(x)
            group.append(x)
            x = permutation[x]
        assert x == i
        yield group


def generate(rng, t):
    if t % 7 < 3:
        n = (2, 3, 8, 16, 17, 12, 22, 33, 5, 32, 21, 47)[t % 12]
        parent = [(0 if t % 7 == 0 else i-1 if t % 7 == 1 else rng.randrange(i))
                  for i in range(1, n)]
        heads = [x for i, p in enumerate(parent, start=1) for x in (i, p)]
        rev = [i ^ 1 for i in range(len(heads))]
        rot = [None] * len(heads)
        for x in range(n):
            ids = [i for i, v in enumerate(heads) if v == x]
            rng.shuffle(ids)
            for i, j in zip(ids, ids[1:] + ids[:1]):
                rot[i] = j
    elif t % 7 == 3:
        n, width = 2, rng.randrange(1, 15)
        heads = [0, 1] * width
        rev = [i ^ 1 for i in range(len(heads))]
        rot = [(i+(-2 if i%2 else 2)) % len(heads) for i in range(len(heads))]
    else:
        data = list(map(int, case(rng, t + 6)[0].split()))
        n, h = data[:2]
        darts = [data[i:i+4] for i in range(4, 4*h+4, 4)]
        queue, seen, keep = deque([0]), {0}, set()
        while queue:
            x = queue.popleft()
            for d, (y, r, *_) in enumerate(darts):
                if y == x and darts[r][0] not in seen:
                    seen.add(darts[r][0])
                    queue.append(darts[r][0])
                    keep.update((d, r))
        for i, (_, r, *_) in enumerate(darts):
            if rng.randrange(6) < t % 3:
                keep.update((i, r))
        key = {x: i for i, x in enumerate(sorted(keep))}
        heads, rot, rev = [], [], []
        for i in key:
            x, r, d, _ = darts[i]
            while d not in keep:
                d = darts[d][2]
            heads.append(x)
            rev.append(key[r])
            rot.append(key[d])
    h = len(heads)
    vertices = list(range(n))
    ids = list(range(h))
    rng.shuffle(ids)
    rng.shuffle(vertices)
    inv = {x: i for i, x in enumerate(ids)}
    heads = [vertices[heads[d]] for d in ids]
    rev, rot = [inv[rev[d]] for d in ids], [inv[rot[d]] for d in ids]
    faces = list(orbits([rot[rev[i]] for i in range(h)]))
    rng.shuffle(faces)
    labels = {d: f for f, group in enumerate(faces) for d in group}
    assert 2*(n+len(faces)) == h+4
    W = 1 if t % 3 == 0 else 100
    w = [1 if W == 1 else rng.randrange(W+1) for _ in range(h)]
    adj = defaultdict(set)
    g = {x: {} for x in range(n)}
    arcs = Counter()
    for d, x in enumerate(heads):
        y = heads[rev[d]]
        adj[x].add(y)
        g[y][x] = min(w[d], g[y].get(x, INF))
        arcs[y, x, w[d]] += 1
    queue, levels = deque([0]), {0: 0}
    while queue:
        x = queue.popleft()
        for u in adj[x]:
            if u not in levels:
                levels[u] = levels[x]+1
                queue.append(u)
    text = [n, h, len(faces), rng.randrange(h)]
    for i in range(h):
        text.extend([heads[i], rev[i], rot[i], labels[i]])
    text += [levels[i] for i in range(n)] + [W] + w
    d = bfs(g) if W == 1 else floyd(g)
    return ' '.join(map(str, text)), (d, arcs, [len(x) for x in faces], W)


def check(line, d, arcs, lengths, W, totals):
    data = iter(map(int, line.split()))
    work, n, h, f = (next(data) for _ in range(4))
    assert work > 0 and 2*(n+f) == h+4 and h == 3*f
    ht, good = zip(*[(next(data), next(data)) for _ in range(n)])
    assert set(d) == {x for x in range(n) if good[x]}
    counts = Counter({0: len(d)})
    for k in lengths:
        for depth in range(1, k//2+1):
            stride = 2**(depth.bit_length()-1)
            counts[depth] += (k+stride-1)//stride
        counts[k//2 + 1] += 1
    assert Counter(ht) == counts
    head, rev, rot, face, true, w = zip(*[
        tuple(next(data) for _ in range(6)) for _ in range(h)])
    assert next(data, None) is None
    assert sorted(rot) == sorted(rev) == list(range(h))
    dual = list(orbits([rot[rev[i]] for i in range(h)]))
    assert len(dual) == f == len(set(face))
    assert all(len(a) == 3 and len({face[i] for i in a}) == 1 for a in dual)
    stars = list(orbits(rot))
    assert len(stars) == n == len(set(head))
    assert all(len({head[i] for i in a}) == 1 for a in stars)
    g = {i: {} for i in range(n)}
    orig = Counter()
    for i, x in enumerate(head):
        y = head[rev[i]]
        assert rev[rev[i]] == i and x != y and abs(ht[x]-ht[y]) <= 1
        assert true[rev[i]] == true[i]
        if true[i]:
            orig[y, x, w[i]] += 1
        else:
            assert w[i] == 3*(ht[x]+ht[y]+1)*W
        g[y][x] = min(w[i], g[y].get(x, INF))
    assert orig == arcs
    for x, row in d.items():
        found = shortest(g, x)[0]
        assert all(c < INF for c in found.values())
        assert {y: found[y] for y in d} == row
    totals['faces'] += len(lengths)
    totals['darts'] += h
    totals['pairs'] += len(d)**2
    totals['max_level'] = max(totals['max_level'], max(ht))
    totals['digons'] += lengths.count(2)


def main():
    p = ArgumentParser()
    p.add_argument('--seed', type=int, default=80545)
    p.add_argument('--cases', type=int, default=96)
    args = p.parse_args()
    rng, totals = Random(args.seed), Counter()
    items = [generate(rng, i) for i in range(args.cases)]
    proc = run(['lake', 'env', 'lean', '--run', '../verification/pad.lean'],
               cwd=LEAN, text=True, input='\n'.join(x for x, _ in items)+'\n',
               capture_output=True)
    if proc.returncode:
        raise RuntimeError(proc.stderr + proc.stdout[-1000:])
    rows = proc.stdout.splitlines()
    assert len(rows) == len(items)
    for line, (_, spec) in zip(rows, items):
        check(line, *spec, totals)
    print('lean_pad.py passed', len(rows), 'spheres', dict(totals))


if __name__ == '__main__':
    main()
