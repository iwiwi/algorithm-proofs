"""Audit the two encodings, stage counts, depth and the historical comparison.
The proof of correctness for the shorter circuit is independent of this script.
"""
import hashlib
import json
from pathlib import Path

from short128 import check, diagrams, require, test

root = Path(__file__).resolve().parents[1] / "networks"
ref = root / "reference" / "Sort_128_1405_29.json"
new = root / "young" / "Sort_128_1403_30.json"


def depth(gates):
    levels = [0] * 128
    for a, b in gates:
        require(type(a) is type(b) is int and 0 <= a < b < 128)
        levels[a] = levels[b] = max(levels[a], levels[b]) + 1
    return max(levels)


def split(gates, wires):
    live = set(wires)
    main, tail = [], []
    for a, b in reversed(gates):
        if a in live and b in live:
            tail.append([a, b])
        else:
            main.append([a, b])
            live.difference_update((a, b))
    return main[::-1], tail[::-1]


def audit():
    require(hashlib.sha256(ref.read_bytes()).hexdigest() ==
            "3f7d544189b447f765e46d603bd91535486d3d5174d42bbba32ace956290fdc5")
    r, n = (json.loads(p.read_bytes()) for p in (ref, new))
    g, h = r["nw"], n["nw"]
    require((r["N"], r["L"], r["D"]) == (128, 1405, 29))
    require((n["n"], n["size"], n["depth"]) == (128, 1403, 30))
    require(n["young"] == [8, 16, 304, 784])
    require((len(g), depth(g), len(h), depth(h)) == (1405, 29, 1403, 30))
    require([list(map(int, line.split())) for line in
             new.with_suffix(".txt").read_text("ascii").splitlines()] == h)
    require(g[:784] == h[:784])
    mid, left = split(g[784:], range(25))
    mid, right = split(mid, range(103, 128))
    require((len(mid), len(left), len(right)) == (511, 55, 55))
    patch = h[1295:1349]
    require(len(patch) == 54 and all(0 <= a < b <= 24 for a, b in patch))
    require(h[784:] == mid + patch + [[127-b, 127-a] for a, b in patch])
    check(new)
    # The line networks are identical. Test the old suffix too.
    test(diagrams(8, 16)[1], g[784:])
    print("PASS Young Merge gates 1405 depth 29, common prefix 784, "
          "middle 511, ends 55 -> 54, text matches JSON")


if __name__ == "__main__":
    audit()

