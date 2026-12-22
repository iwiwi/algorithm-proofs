"""Compare Reach.Replay.native_stream with fresh directed BFS.

The independent side has no drawing, separator, terminal summary, or phase.
NetworkX is used only for the undirected promise and rotation regression.
"""
import argparse
import json
import subprocess
from collections import Counter, deque
from itertools import permutations, product
from pathlib import Path
from random import Random

import networkx as nx

ROOT = Path(__file__).resolve().parents[1] / "lean"
RUN = ROOT / "results" / "indexed" / "commands"
INS, DEL, ASK = 1, 2, 3


def bfs(n, edges, source):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
    seen = {source}
    queue = deque([source])
    while queue:
        a = queue.popleft()
        for b in adj[a]:
            if b not in seen:
                seen.add(b)
                queue.append(b)
    return seen


def components(n, edges):
    rows = [bfs(n, edges, a) for a in range(n)]
    return len({frozenset(b for b in rows[a] if a in rows[b]) for a in range(n)})


def support(n, edges):
    g = nx.Graph()
    g.add_nodes_from(range(n))
    g.add_edges_from((a, b) for a, b in edges if a != b)
    ok, emb = nx.check_planarity(g)
    if not ok:
        raise AssertionError(("nonplanar input", n, sorted(edges)))
    return emb


def change(edges, k, x, y):
    if k == INS:
        edges.add((x, y))
    elif k == DEL:
        edges.discard((x, y))
    else:
        raise ValueError(k)


def all_pairs(n):
    return [(ASK, a, b) for a, b in product(range(n), repeat=2)]


def case(n, start, edits, before=True, all_after=True):
    commands = all_pairs(n) if before else []
    for k, a, b in edits:
        commands.append((k, a, b))
        if all_after:
            commands.extend(all_pairs(n))
        else:
            commands.extend([(ASK, a, b), (ASK, b, a)])
    return n, list(start), commands


def check(name, args, counts, states=None):
    n, start, ops = args
    edges = set(start)
    assert len(edges) == len(start)
    assert all(0 <= x < n and 0 <= y < n for x, y in edges)
    support(n, edges)
    scc = components(n, edges)
    expected = []
    data = [n, len(start)] + [v for e in start for v in e]
    length = 0
    for k, a, b in ops:
        data.extend((k, a, b))
        assert 0 <= a < n and 0 <= b < n
        if k == ASK:
            yes = b in bfs(n, edges, a)
            counts["true" if yes else "false"] += 1
            counts["queries"] += 1
            if states is not None:
                states.setdefault(frozenset(edges), set()).add((a, b))
            expected.append("1" if yes else "0")
            continue
        length += 1
        assert 0 <= n < 255  # In these tests the prescribed period is 8.
        counts["edits"] += 1
        if length % 8 == 0:
            counts["resets"] += 1
        if a == b:
            counts["loop_writes"] += 1
        if ((a, b) in edges) == (k == INS):
            counts["idempotent"] += 1
        change(edges, k, a, b)
        support(n, edges)
        new_scc = components(n, edges)
        if new_scc < scc:
            counts["merges"] += 1
        if new_scc > scc:
            counts["splits"] += 1
        scc = new_scc
        expected.append("-")
    batch = subprocess.run([str(RUN)], cwd=ROOT, input=" ".join(map(str, data)) + "\n",
                           check=True, capture_output=True, text=True)
    if batch.stderr:
        raise RuntimeError(batch.stderr)
    got, = batch.stdout.splitlines()
    if len(got) != len(expected):
        raise AssertionError((name, "length", len(got), len(expected)))
    for i, (actual, ref) in enumerate(zip(got, expected)):
        if actual != ref:
            raise AssertionError((name, start, ops[:i+1], actual, ref))
    counts["instances"] += 1
    print(name, "ok", length, "edits", len(ops) - length, "queries", flush=True)


def gray(n, loops=False):
    options = list(product(range(n), repeat=2) if loops else permutations(range(n), 2))
    old = 0
    for i in range(1, 1 << len(options)):
        g = i ^ (i >> 1)
        bit = old ^ g
        a, b = options[bit.bit_length()-1]
        yield INS if bit & g else DEL, a, b
        old = g


def exhaustive(n, counts, loops=False):
    # Split only on reset boundaries. Each individual run has long online
    # stretches and starts from an explicit list of the current graph.
    rows, states, edges = list(gray(n, loops)), {}, set()
    for i in range(0, len(rows), 64):
        part = rows[i:i+64]
        check(f"gray-{n}-{i:04}", case(n, sorted(edges), part, before=(i == 0)), counts, states)
        for op in part:
            change(edges, *op)
    assert len(states) == 2**(n*n if loops else n*(n-1))
    assert all(len(pairs) == n*n for pairs in states.values())
    print("fully observed states", n, len(states), flush=True)


def redraw(quick):
    # Remove all four rim edges. The inherited cyclic order at the two
    # poles prevents addition of the diagonal between opposite rim vertices.
    spokes = [(0, i) for i in range(2, 6)] + [(i, 1) for i in range(2, 6)]
    rim = [(2, 3), (3, 4), (4, 5), (5, 2)]
    emb = support(6, spokes + rim)
    for x, y in rim:
        emb.remove_edge(x, y)
    emb.check_structure()
    seen = set()
    faces = [set(emb.traverse_face(x, y, seen)) for x, y in emb.edges() if (x, y) not in seen]
    assert faces and all(not {2, 4} <= f for f in faces)
    support(6, spokes + [(2, 4)])
    seq = [(DEL, a, b) for a, b in rim]
    seq += [(INS, 2, 4), (INS, 4, 2), (INS, 1, 2), (INS, 4, 0),
            (DEL, 2, 4), (INS, 3, 5), (DEL, 1, 2), (DEL, 4, 0), (INS, 2, 4),
            (DEL, 2, 4), (DEL, 4, 2), (DEL, 3, 5)]
    if quick:
        seq = seq[:8]
    return case(6, spokes + rim, seq, before=not quick, all_after=not quick)


def cases(quick):
    yield "empty", case(0, [], [])
    yield "loops", case(1, [(0, 0)], [(k, 0, 0) for k in [1, 2, 2, 1, 1, 2, 2, 1, 2]])
    start = [(0, 1), (1, 0), (1, 2), (2, 1), (2, 2)]
    edits = [(2, 1, 0), (2, 1, 0), (1, 2, 0), (1, 2, 0), (2, 1, 2),
             (1, 0, 1), (1, 0, 2), (2, 2, 0), (1, 2, 1), (1, 1, 0),
             (2, 1, 0), (2, 1, 0), (2, 2, 2), (1, 1, 2), (1, 0, 0), (2, 0, 0)]
    yield "repeated-write", case(3, start, edits[:8] if quick else edits)
    yield "forced-redraw", redraw(quick)
    if quick:
        return
    edits = [(1, 0, 1), (1, 1, 0), (1, 1, 2), (1, 2, 3),
             (1, 3, 4), (1, 4, 5), (1, 5, 0), (1, 5, 2),
             (2, 2, 3), (2, 5, 0), (2, 1, 2), (2, 5, 2),
             (1, 0, 5), (1, 5, 3), (1, 0, 3), (1, 5, 1), (1, 3, 2)]
    yield "joins-and-splits", case(6, [], edits)
    rng = Random(20261220)
    start = [(i, (i+1) % 4) for i in range(4)] + [(0, 2), (3, 1)]
    ops = [(rng.randrange(1, 3), rng.randrange(4), rng.randrange(4)) for _ in range(32)]
    yield "cycle-updates", case(4, start, ops)
    # Query several unrelated sources in the same phase, just before reset,
    # then ask the same questions in reverse order.
    start = [(0, 1), (1, 2), (2, 0), (3, 2)]
    ops = [(1, 0, 1)] * 7 + all_pairs(4) + all_pairs(4)[::-1] + [(2, 1, 2)] + all_pairs(4)
    yield "rollback", (4, start, ops)


def main():
    if not __debug__:
        raise RuntimeError("Run without Python -O")
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--quick", action="store_true")
    group.add_argument("--gray4", action="store_true")
    group.add_argument("--validate-inputs", action="store_true")
    opts = parser.parse_args()
    counts = Counter()
    if opts.validate_inputs:
        for _, (n, start, ops) in cases(False):
            edges = set(start)
            support(n, edges)
            for op in ops:
                if op[0] != ASK:
                    change(edges, *op)
                    support(n, edges)
        print("input promises checked")
        return
    if opts.gray4:
        exhaustive(4, counts)
    else:
        for name, example in cases(opts.quick):
            check(name, example, counts)
        if not opts.quick:
            exhaustive(2, counts, loops=True)
            exhaustive(3, counts)
            assert counts["splits"] > 0 and counts["merges"] > 0
    print(json.dumps(dict(counts), sort_keys=True))


if __name__ == "__main__":
    main()
