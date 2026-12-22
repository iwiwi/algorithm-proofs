"""A 255-vertex trajectory that crosses the 64th edit and changes embeddings.

Use bit-parallel transitive closure and BFS on the live raw arcs as references.
Run after building the indexed evaluator with test.sh.
"""
import argparse
import json
import subprocess
from collections import Counter

from test_poll import ASK, DEL, INS, ROOT, RUN, bfs, change, redraw, support


def warshall(n, arcs):
    rows = [1 << v for v in range(n)]
    for x, y in arcs:
        rows[x] |= 1 << y
    for k, after in enumerate(rows):
        mask = 1 << k
        for j, row in enumerate(rows):
            if row & mask:
                rows[j] |= after
    return rows


def scenario():
    n = 255
    # The poles and rim of the embedding obstruction have sparse names,
    # including the two largest allowed vertex identifiers.
    old_n, start, commands = redraw(False)
    names = [251, 254, 253, 2, 7, 128]
    assert len(names) == old_n
    initial = [(names[a], names[b]) for a, b in start]
    edits = [(kind, names[x], names[y]) for kind, x, y in commands if kind != ASK]
    chain = [254, 0, 4, 9, 14, 24, 39, 56, 72, 83, 101, 114, 129, 137, 148,
             157, 181, 203, 222, 240, 250]
    assert len(set(chain).union(names)) == 26
    path = list(zip(chain, chain[1:]))
    edits.extend((INS, a, b) for a, b in path)
    edits.extend((INS, b, a) for a, b in reversed(path))
    assert len(edits) == 56
    # The deletion of the forward bridge first destroys strong connectivity.
    # Both directions then disappear. Add a return path, closing the large
    # directed cycle by reinstalling the forward bridge on the reset command.
    edits.extend([(DEL, 101, 114), (DEL, 101, 114), (INS, 250, 250), (INS, 101, 250),
                  (DEL, 101, 250), (DEL, 114, 101), (INS, 250, 251), (INS, 101, 114),
                  (DEL, 250, 251), (INS, 114, 101), (DEL, 250, 250), (DEL, 250, 250),
                  (INS, 1, 250), (INS, 251, 1)])
    assert edits[63] == (INS, 101, 114) and len(edits) == 70
    requests = []
    for age in range(len(edits)+1):
        if age:
            requests.append(edits[age-1])
        if age in (0, 3, 4, 5, 6, 7, 8, 15, 16):
            requests.extend([(ASK, 253, 7), (ASK, 7, 253)])
        if age in (0, 17, 35, 36, 37, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 70):
            requests.extend([(ASK, 251, 250), (ASK, 250, 254)])
        if age in (0, 63, 64, 65, 70):
            requests.extend([(ASK, 250, 251), (ASK, 254, 251), (ASK, 252, 252),
                             (ASK, 252, 251), (ASK, 251, 250)])
        if age == 64:
            requests.extend((ASK, a, b) for a, b in zip(chain, chain[1:]))
    return n, initial, requests


def reference():
    n, initial, requests = scenario()
    vertices = {v for _, a, b in requests for v in (a, b)}
    assert all(v in range(n) for v in vertices)
    t = 1 << (((n+1).bit_length()-1)//8+1)
    period = t**3
    assert period == 64
    arcs = set(initial)
    assert len(arcs) == len(initial)
    support(n, arcs)
    rows = warshall(n, arcs)
    witness, data = [], [n, len(initial)] + [v for xy in initial for v in xy]
    counts = Counter(vertices=n, initial=len(initial), period=period)
    for k, a, b in requests:
        data.extend([k, a, b])
        if k == ASK:
            yes = (rows[a] >> b) & 1
            assert yes == (b in bfs(n, arcs, a))
            if counts["edits"] == period and a != 252:
                assert yes
            counts["queries"] += 1
            counts["true" if yes else "false"] += 1
            witness.append(str(yes))
        else:
            counts["edits"] += 1
            if (k == INS) == ((a, b) in arcs):
                counts["idempotent"] += 1
            change(arcs, k, a, b)
            support(n, arcs)
            rows = warshall(n, arcs)
            if counts["edits"] == period:
                assert all(rows[x] == rows[251] for x in range(n) if rows[251] >> x & 1)
                assert rows[251].bit_count() == 26
                counts["cycle_scc"] = 26
            witness.append("-")
    return " ".join(map(str, data)) + "\n", "".join(witness), dict(counts)


def main():
    if not __debug__:
        raise RuntimeError("Run without Python -O")
    ap = argparse.ArgumentParser()
    ap.add_argument("--reference-only", action="store_true")
    args = ap.parse_args()
    data, expected, counts = reference()
    if args.reference_only:
        print("Reference only", json.dumps(counts, sort_keys=True))
        return
    exe = RUN
    batch = subprocess.run([str(exe), "--inspect"], cwd=ROOT, input=data,
                           stdout=subprocess.PIPE, text=True, check=True)
    actual, = batch.stdout.splitlines()
    if actual != expected:
        raise AssertionError((actual, expected))
    print("Threshold ok", exe.name, json.dumps(counts, sort_keys=True))


if __name__ == "__main__":
    main()
