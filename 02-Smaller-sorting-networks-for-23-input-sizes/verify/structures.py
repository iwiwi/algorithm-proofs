"""Independent expansion of the periodic merges, packets, edits and axis maps.

Only small data files and the frozen 128-input pair list are needed.
"""
from itertools import combinations_with_replacement, product
import json

from finite import (ROOT, data, endpoints, flip, ideals, join_test, legal, low_part,
                    packed, require, run, seed, staggered)

BINARY = [(2, 4), (3, 5), (1, 2), (3, 4)]
QUATERNARY = [(2, 8), (3, 9), (1, 4), (3, 6), (3, 8), (2, 4), (3, 5), (3, 4)]


def pattern(rows, stride, template):
    for x, y in template:
        delta = y%4 - x + 4*stride*(y//4)
        for a in range(x, 4*rows-delta, 4):
            yield a, a+delta


def templates():
    for r, t in ((2, BINARY), (4, QUATERNARY)):
        columns = [range(i, 4*r, 4) for i in range(4)]
        states = [v[::-1] for v in combinations_with_replacement(range(r+1), 4)]
        count = join_test(4*r, columns, states, list(pattern(r, 1, t)))
        print("periodic", r, "profiles", count)


def periodic(g, rows, side):
    r = side.bit_length()-1
    require(g in (2, 4) and 1 << r == side <= rows, "periodic dimensions")
    if g == 2:
        for i in reversed(range(r)):
            distance = (2 << i) - 1
            for a in range(1, 2*rows-distance, 2):
                yield a, a+distance
    else:
        for i in range(r-2, -1, -2):
            yield from pattern(rows, 1 << i, QUATERNARY)
        if r%2:
            yield from pattern(rows, 1, BINARY)


def lift(side, k, sub, h=None):
    g = 2 if k in (2, 8) else 4
    n = side*(side if h is None else h)*k
    work = [(a*g+j, b*g+j) for j in range(g) for a, b in sub]
    work.extend(periodic(g, n//g, side))
    return work


def positions(h, m, k):
    values = []
    for i in range(k*h):
        for j in range(m):
            row = i//k
            x = m*row+j
            if m == 16:
                q = row%2 + 2*(j%2) if h == 12 else 2*(row%2) + j%2
                x = 4*(8*(row//2) + j//2) + q
            values.append(k*x + i%k)
    require(sorted(values) == list(range(m*h*k)), "layout")
    for i, v in enumerate(values):
        if i%m:
            require(values[i-1] < v, "row order")
        if i >= m:
            require(values[i-m] < v, "column order")
    return values


def revised(t, h, m, k, key):
    spec = json.loads((ROOT / "data" / f"tail{key}.json").read_bytes())
    w = spec["width"]
    a = legal(w, list(map(tuple, spec["gates"])))
    n = h*m*k
    core, _ = low_part(t, w)
    body, _ = low_part(flip(n, core), w)
    new = flip(n, body) + a + flip(n, a)
    return endpoints(h*k, m, positions(h, m, k), w, t, new)


def narrow(base, k):
    """Check the two successive, reflected changes for the 12-row construction."""
    if k == 1:
        return base
    g = 2 if k == 8 else 4
    raw = lift(16, k, narrow(base, k//g), 12)
    n = 192*k
    pos = positions(12, 16, k)
    require(pos[16] == 1 and all(x+y == n-1 for x, y in zip(pos, pos[::-1])),
            "12-row layout")
    if k == 4:
        # Two reflected edits, commuting only to locate the terminal parts.
        t = raw
        for _ in range(2):
            pre, part = low_part(t, 33)
            part.remove((1, 16))
            part.remove((2, 32))
            part.remove((2, 16))
            part.insert(part.index((16, 32)), (2, 32))
            t = flip(n, pre + [(1, 16)] + part)
        return endpoints(12*k, 16, pos, 33, raw, t)

    tests = [(1 << min(17, j+1)) - 1 if i == 0 else (1 << 17) - 1
             for i in range(12*k) for j in range(16)]
    bits = [0]*n
    for w, value in zip(pos, tests):
        bits[w] = value
    for _ in range(2):
        a, b, c = (4, 64, 8) if k == 8 else (16, 32, 4)
        t = raw.copy()
        t.remove((1, 16))
        t.remove((1, c))
        t.insert(t.index((a, b)), (1, b))
        require(all(j != 1 for i, j in raw+t), "second-row minimum")
        require([p for p in t if 1 not in p] == [p for p in raw if 1 not in p], "other gates")
        require(run(bits, t) == run(bits, raw), "one-row edit")
        raw = flip(n, t)
    print("second-row check", n, "17 per end")
    return raw


def patch():
    # Projections of four parity counts just after spacing eight.
    words = set()
    cases = 0
    for a in range(32):
        for b, c in product(range(a+1), repeat=2):
            for e in range(min(b, c)+1):
                v = abs(a+e-b-c)
                if v*(v-1) > 2*e:
                    continue
                cases += 1
                z = [sum((x+7-j)//8 for x in (a, b, c, e)) for j in range(8)]
                words.add(sum(1 << i for i in range(24) if 2*(i//16)+i%2 >= z[i//2%8]))
    require((cases, len(words)) == (39036, 237) and 0 in words, "profile counts")
    print("packet patch", cases, "tuples", len(words), "words")
    return packed(sorted(words), 24)


def packets(d, samples):
    n = 4*d*d
    first = [(2*i+1, 2*(i+d)) for i in range(2*d*d-d)]
    prefix, lo, hi, middle = first, [], [], []
    moved_past = set()
    for r in reversed(range(d.bit_length()-1)):
        s = 1 << r
        count = 2*d*d//s
        layer, next_layer = [], []
        for t in range(count-1):
            for j in range(s):
                a = 2*(t*s+j)
                if t%2:
                    layer.extend(((a, a+2*s), (a+1, a+2*s+1)))
                else:
                    back = count-2-t
                    if s == 2 and min(t, back) == 0:
                        continue
                    if s >= 4 and (min(t, back) <= s-2 or
                                   (t == s and j < s//2) or (back == s and j >= s//2)):
                        continue
                next_layer.append((a+1, a+2*s))
        for stage in (layer, next_layer):
            require(len(set(i for p in stage for i in p)) == 2*len(stage), "layer")
            if s > 4:
                prefix.extend(stage)
                continue
            limit = 15 if s == 1 else 16
            for a, b in stage:
                if a < limit or b >= n-limit:
                    require(a not in moved_past and b not in moved_past, "patch order")
                    (lo if a < limit else hi).append((a, b))
                else:
                    middle.append((a, b))
                    moved_past.update((a, b))
    new = data("patch", 24)
    require(len(new) == 36 and len(lo) == len(hi) == 40, "patch sizes")
    for t in (lo, flip(n, hi)):
        require(run(samples, legal(24, t)) == run(samples, new), "patch differs")
    gates = prefix + new + flip(n, new) + middle
    require(12*len(gates) == (12*d.bit_length()-7)*n - 60*d + 4, "join cost")
    print("packet join", 2*d, len(gates))
    return gates


def square_chain(seed16, old, tests):
    names = [0]*256
    for i, u in enumerate(positions(16, 16, 1)):
        names[u] = i
    mapped = []
    for a, b in seed16:
        x, y = names[a], names[b]
        if x > y:
            names[a], names[b] = y, x
        mapped.append((names[a], names[b]))
    require(names == list(range(256)), "row-major conversion")
    out = {16: mapped}
    for m in (32, 64, 128, 256):
        quarter = out[m//2]
        t = []
        for p, q in product(range(2), repeat=2):
            group = [m*i+j for i in range(p, m, 2) for j in range(q, m, 2)]
            t.extend((group[a], group[b]) for a, b in quarter)
        t.extend(packets(m//2, tests))
        if m == 32 and not old:
            t = revised(t, 32, 32, 1, "G32")
        print("square", m, len(t))
        out[m] = t
    return out


def axes(pos, m, column, row):
    for j in range(m):
        group = pos[j::m]
        for a, b in column:
            yield group[a], group[b]
    for i in range(0, len(pos), m):
        group = pos[i:i+m]
        for a, b in row:
            yield group[a], group[b]


def remove_seven(base):
    missing = {256, 264, 272, 280, 288, 320, 368}
    labels = {x: i for i, x in enumerate(j for j in range(768) if j not in missing)}
    for a, b in base:
        if a in missing:
            if b not in missing:
                missing.remove(a)
                missing.add(b)
                labels[a] = labels.pop(b)
        elif b not in missing:
            if labels[a] > labels[b]:
                labels[a], labels[b] = labels[b], labels[a]
            yield labels[a], labels[b]
    require(missing == set(range(761, 768)) and labels == {j: j for j in range(761)},
            "final order after splicing")


def build(lines, old):
    """Check all reusable ingredients, then give one stream per requested width."""
    m12, m16 = seed(12), seed(16)
    if old:
        y = data("priorY6", 48)
        require(ideals(list(product(range(6), range(8))), y) == 3003, "prior quarter")
        m12 = [(4*a+i, 4*b+i) for i in range(4) for a, b in y] + data("J6", 192)
        lines[192] = staggered(192, data("prior192", 192), 4, lines[48])
    for n in (768, 1536, 3072):
        k = n//192
        t = list(axes(positions(12, 16, k), 16, lines[12*k], lines[16]))
        lines[n] = t + narrow(m12, k)
    lines[761] = list(remove_seven(lines[768]))
    block = {1: m16}
    for k in (1, 2, 4, 8, 16):
        n = 256*k
        if k > 1:
            t = lift(16, k, block[k//(2 if k in (2, 8) else 4)])
            block[k] = t if old else revised(t, 16, 16, k, n)
        t = list(axes(positions(16, 16, k), 16, lines[16*k], lines[16]))
        lines[n] = t + block[k]
    squares = square_chain(m16, old, patch())

    def expand(n):
        if n < 8192:
            yield from lines[n]
            return
        side = {8192: 32, 16384: 64, 32768: 128}.get(n, 256)
        k = n//(side*side)
        layout = positions(side, side, k)
        yield from axes(layout, side, lines[side*k], lines[side])
        if side < 256:
            t = squares[side]
            for z in ([4, 8] if k == 8 else [k]):
                t = lift(side, z, t)
                if not old:
                    t = revised(t, side, side, z, f"G{side}x{z}")
            yield from t
            return
        # The eight-way case serializes the independent squares first.
        for j in range(k):
            for a, b in squares[256]:
                yield k*a+j, k*b+j
        if k in (4, 8):
            for j in range(k//4):
                for a, b in periodic(4, 65536, 256):
                    yield (k//4)*a+j, (k//4)*b+j
        if k in (2, 8):
            yield from periodic(2, n//2, 256)

    return expand

