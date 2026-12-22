"""Single-level repair regressions. No statistic here is a proof of a time exponent."""
import argparse
from collections import Counter
from itertools import pairwise
import json
from random import Random

from prototype.plane import Layout, Face, grid, wheel, key
from prototype.single import Online, Profiles
from tests.oracle import floyd, static_paths


def translate(g, dx, dy, stride):
    points = {j: (x+dx, y+dy) for j, (x, y) in g.coords.items()}
    name = {j: stride*y+x for j, (x, y) in points.items()}
    change = lambda e: key((name[e[0]], name[e[1]]))
    return Layout({name[j]: p for j, p in points.items()},
                  [Face(tuple(name[j] for j in f.verts), {}, f.outer) for f in g.faces],
                  [(tuple(name[j] for j in vs), [change(e) for e in es])
                   for vs, es in g.cells],
                  {change(e): j for e, j in g.owner.items()})


def oracle_tile(t, stats):
    """Reconstruct labels and routes by Bellman-Ford on all underlying darts."""
    private, paths = static_paths(t.layout, t.hi.weight, sorted(t.marks))
    now, _ = static_paths(t.layout, t.true.weight, sorted(t.marks))
    encode = t.layout.packing.from_oracle
    for s in t.marks:
        for v in t.marks:
            assert t.prices[s, v] == encode(now[s][v]), (s, v, t.L)
            stats['true_marked_pairs'] += 1
    for f in t.faces:
        failures = Counter()
        for g in f.groups:
            for rows in g.bins.values():
                assert sum(r in g.slots for r in rows) == min(len(rows), f.H)
                meeting = None
                for r in rows:
                    v = r[1]
                    a = paths[g.a][v]
                    b = paths[g.b][v]
                    j = 1
                    while j < min(len(a), len(b)) and a[-j-1] == b[-j-1]:
                        j += 1
                    if meeting is None:
                        meeting = a[-j]
                    assert meeting == a[-j]
                    via = all(meeting in paths[s][v] for s in g.src)
                    failures[r] += not via
                    assert (v in g.protected) == (len(rows) > f.H and via)
                    stats['meeting_checks'] += 1
                    for i, s in enumerate(g.src):
                        assert g.price(i, r) == encode(private[s][v]), (s, v, t.L)
                        stats['private_occurrence_labels'] += 1
        assert max(failures.values(), default=0) <= 1
        stats['failed_occurrences'] += sum(failures.values())
    return paths


def every_pair(o, prices, stats):
    exact = floyd(o.points, prices)
    for s, row in exact.items():
        for t in o.points:
            value = o.ask(s, t)
            assert value == row.get(t), (s, t, row.get(t), value)
            stats['unreachable'] += value is None
            stats['zero_off_diagonal'] += s != t and value == 0
            stats['finite'] += value is not None


def users(t, old_paths, e, stats):
    uses = {s: {v for v, p in row.items() if e in pairwise(p)}
            for s, row in old_paths.items()}
    for f in t.faces:
        for g in f.groups:
            for v in t.hi.ports:
                hit = any(v in uses[s] for s in g.src)
                ends = v in uses[g.a] or v in uses[g.b]
                if hit:
                    assert v in g.warned
                    stats['genuine_hits'] += 1
                    stats['interior_only_hits'] += not ends
                stats['alarm_checks'] += 1


def scenario(layouts, initial, changes, width, quota, z, stats, limit):
    initial = dict(initial)
    graph = Online(layouts, initial, limit, width, quota, z, stats)
    stats['scenarios'] += 1
    paths = [oracle_tile(t, stats) for t in graph.tiles]
    every_pair(graph, initial, stats)
    for e, c in changes:
        i = graph.owner[key(e)]
        t = graph.tiles[i]
        old_paths = paths[i]
        initial[e] = c
        graph.edit(e, c)
        if t.L:
            users(t, old_paths, e, stats)
        paths[i] = oracle_tile(t, stats)
        stats['broken_paths'] += sum(path != paths[i][s][v] for s, row in old_paths.items()
                                     for v, path in row.items())
        every_pair(graph, initial, stats)


def chart_regression(stats):
    # Same low values on both ends, tied columns, two identical sites.
    b = [[5, 5, 5, 5, 5, 5], [7, 5, 3, 3, 5, 7], [7, 5, 3, 3, 5, 7]]
    p = Profiles(6, b, 12, stats)
    for x in range(6):
        for y in range(6):
            fn = p.chart([x, y, y])
            assert [fn(i) for i in range(6)] == [min(5+x, c+y) for c in b[1]]


def run(seed, scale):
    rng = Random(seed)
    stats = Counter()
    chart_regression(stats)
    # Right and left sides share a separator. Direction ownership is fixed.
    pair = [translate(grid(4, 4, 2, 2, diagonal=True), d, 0, 9) for d in [0, 4]]
    small = grid(3, 2, 2, 2)
    arc = min(small.owner)
    scenario([small], {arc: 0}, [(arc, v) for v in [1, 0, 2, 2, 0]], 1, 1, 1, stats, 2)
    empty = grid(2, 2, 2, 2)
    scenario([empty], {}, [], 4, 1, 2, stats, 0)
    plans = [
        ([grid(4, 4, 2, 2, diagonal=True)], 5, 2, 3, 'zero'),
        ([grid(4, 3, 2, 2)], 3, 4, 4, 'oneway'),
        ([wheel(11)], 4, 3, 3, 'zero'),
        ([wheel(9)], 5, 1, 2, 'sparse'),
        ([grid(6, 6, 2, 2, (2, 2, 4, 4), True)], 5, 5, 3, 'small'),
        (pair, 4, 3, 3, 'sparse'),
        ([grid(5, 4, 3, 2)], 6, 2, 4, 'wide'),
        ([grid(4, 4, 2, 2)], 16, 1, 2, 'zero'),
        ([wheel(13)], 3, 2, 4, 'small'),
    ]
    for layouts, width, quota, z, mode in plans:
        edges = sorted({e for g in layouts for e in g.owner})
        all_arcs = [arc for e in edges for arc in (e, e[::-1])]
        limit = 2**86+13 if mode == 'wide' else 50
        if mode == 'zero':
            initial = {e: 0 for e in all_arcs}
        elif mode == 'oneway':
            initial = {e: 1 for e in edges}
        elif mode == 'sparse':
            initial = {e: rng.randrange(4) for e in all_arcs if rng.randrange(4) == 0}
        else:
            initial = {e: rng.choice([0, 1, 2, limit//2, limit-1]) for e in all_arcs}
        edges = sorted(initial)
        a = edges[len(edges)//2]
        b = edges[-1]
        steps = [(a, v) for v in [10, 2, 6, limit, 0, limit, limit, 0]]
        steps += [(b, c) for c in [limit, 0, 8, 1]]
        # Alternate adversarial changes with seeded random edits.
        for k in range(8*scale):
            e = rng.choice(edges)
            c = rng.choice([0, 0, 1, 2, 3, 10, limit, rng.randrange(limit+1)])
            steps.append((e, c))
            if k % 5 == 3:
                steps.extend([(e, 0), (e, c)])
        scenario(layouts, initial, steps, width, quota, z, stats, limit)

    # Ensure all the delicate cases are actually exercised.
    for name in ('covered_occurrences', 'failed_occurrences', 'hidden_splits', 'temporary_warm',
                 'nonselected_explicit', 'uncertified_heavy', 'asymmetric_alarms', 'hidden_tails', 'repeated_sites',
                 'interior_only_hits', 'saved_by_overlay', 'meeting_best', 'direct_best',
                 'cold_relaxations', 'increases', 'decreases', 'same', 'broken_paths',
                 'unreachable', 'zero_off_diagonal', 'marked_only', 'restarts'):
        assert stats[name] > 0, (name, stats)
    assert stats['global_ledgers'] == stats['assignments'] == stats['epoch_ledgers']
    assert stats['ordered_queries'] == stats['unreachable'] + stats['finite']
    print(json.dumps({'seed': seed, 'scale': scale, 'statistics': stats}, sort_keys=True, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--seed', type=int, default=1205023)
    parser.add_argument('--scale', type=int, default=1)
    args = parser.parse_args()
    assert __debug__
    run(args.seed, args.scale)
