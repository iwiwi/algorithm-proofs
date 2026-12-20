"""Independent exhaustive check by reachable sets. A set bit denotes a zero key."""
from itertools import product
from math import prod
from pathlib import Path
import re


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(file, n, depth, size):
    layers = []
    for line in file.read_text(encoding="ascii").splitlines():
        require(re.fullmatch(r"[0-9]+,[0-9]+( [0-9]+,[0-9]+)*", line), "syntax")
        row = [(int(a), int(b)) for a, b in re.findall(r"(\d+),(\d+)", line)]
        ends = [i for pair in row for i in pair]
        require(len(set(ends)) == len(ends), "wire reused")
        require(all(0 <= i < j < n for i, j in row), "endpoints")
        layers.append(row)
    require(len(layers) == depth and sum(map(len, layers)) == size, "counts")
    return layers


def apply(mask, gates):
    for i, j in gates:
        if mask & (1 << j) and not mask & (1 << i):
            mask ^= (1 << i) | (1 << j)
    return mask


def prefixes(group):
    """Masks of all sorted words on these positions."""
    word = 0
    out = {word}
    for i in sorted(group):
        word |= 1 << i
        out.add(word)
    return out


def by_components(n, layers):
    # Disjoint sets of inputs give independent factors until a layer joins them.
    factors = [({i}, {0, 1 << i}) for i in range(n)]
    counts = []
    largest = 0
    for t, layer in enumerate(layers, 1):
        groups = [g for g, _ in factors]
        for i, j in layer:
            a = next(g for g in groups if i in g)
            b = next(g for g in groups if j in g)
            if a != b:
                groups.remove(a)
                groups.remove(b)
                groups.append(a | b)
        new = []
        for g in groups:
            old = [images for h, images in factors if h <= g]
            largest = max(largest, prod(map(len, old)))
            local = [(i, j) for i, j in layer if i in g]
            images = {apply(sum(parts), local) for parts in product(*old)}
            new.append((g, images))
        factors = new
        counts.append(prod(len(images) for _, images in factors))
        if t == (5 if n == 45 else 4):
            print(n, "factors", sorted((len(g), len(s)) for g, s in factors))
    final = {sum(p) for p in product(*(s for _, s in factors))}
    require(final == prefixes(range(n)), "unsorted output")
    print(n, "largest product", largest)
    print(n, "layer images", *counts)


def local_sort(group, steps):
    gates = [(i, j) for i, j in steps if i in group]
    require(all((i in group) == (j in group) for i, j in steps), "group boundary")
    states = {sum(p) for p in product(*((0, 1 << i) for i in group))}
    require({apply(x, gates) for x in states} == prefixes(group), "local sort")


def check_schedule(heights, merge):
    """Reconstruct the physical merge gates from the shifts in the paper."""
    shifts = [(0,3,12), (2,3,0), (1,2,0),
              (0,3,8), (0,2,4), (1,3,4), (0,3,2), (0,3,0),
              (1,2,0), (1,2,2), (2,3,0), (0,1,0), (2,3,1),
              (0,1,1), (0,2,1), (1,3,1), (0,3,1), (1,2,0)]
    plan = []
    counts = [len(heights)]
    for i, j, q in shifts:
        needed, after = set(), set()
        for h in heights:
            a, b = h[i] - q, h[j]
            if (q > 0 and a > b) or (q == 0 and a < b):
                for r in range(min(a, b), max(a, b)):
                    needed.add(tuple(sorted((4 * (r + q) + i, 4 * r + j))))
                h = list(h)
                h[i], h[j] = b + q, a
            after.add(tuple(h))
        plan.append(needed)
        heights = after
        counts.append(len(heights))
    for h in heights:
        require(h == tuple((sum(h) + 3 - i) // 4 for i in range(4)), "heights")
    free = [len(merge)] * 49
    schedule = [[] for _ in merge]
    for step in reversed(plan):
        for i, j in step:
            t = min(free[i], free[j]) - 1
            require(t >= 0, "merge depth")
            free[i] = free[j] = t
            schedule[t].append((i, j))
    require(list(map(sorted, schedule)) == list(map(sorted, merge)), "schedule")
    print(49, "height images", *counts)
    print(49, "active gates per shift", *map(len, plan))


def by_columns(layers):
    # Read the phases directly from the physical layers. Check that moving
    # all row gates, then all column gates, to the front is legal.
    rows = [range(i, min(i + 4, 49)) for i in range(0, 49, 4)]
    cols = [range(j, 49, 4) for j in range(4)]
    last = [0] * 49
    row_sort, col_sort, merge = [], [], []
    for t, layer in enumerate(layers, 1):
        merge.append([])
        for i, j in layer:
            if t <= 3 and i // 4 == j // 4:
                p = 0
                row_sort.append((i, j))
            elif i % 4 == j % 4:
                p = 1
                col_sort.append((i, j))
            else:
                p = 2
                merge[-1].append((i, j))
            require(p >= max(last[i], last[j]), "phase order")
            last[i] = last[j] = p

    heights = {(0, 0, 0, 0)}
    for row in rows:
        local_sort(row, row_sort)
        heights = {tuple(h[j] + (j < z) for j in range(4))
                   for h in heights for z in range(len(row) + 1)}
    for col in cols:
        local_sort(col, col_sort)
    check_schedule(heights, merge)
    images = {sum(1 << i for col, z in zip(cols, h) for i in col[:z])
              for h in heights}
    counts = [len(images)]
    for layer in merge:
        if layer:
            images = {apply(x, layer) for x in images}
            counts.append(len(images))
    require(images == prefixes(range(49)), "unsorted merge")
    print(49, "phase sizes", len(row_sort), len(col_sort), sum(map(len, merge)))
    print(49, "merge images", *counts)


if __name__ == "__main__":
    data = Path(__file__).resolve().parents[1] / "data"
    for n, d, m in ((35, 15, 234), (36, 15, 243), (45, 17, 343), (49, 18, 387)):
        net = read(data / f"{n}-{d}.net", n, d, m)
        if n == 49:
            by_columns(net)
        else:
            by_components(n, net)
        print("IMAGES OK", n, d, m)
