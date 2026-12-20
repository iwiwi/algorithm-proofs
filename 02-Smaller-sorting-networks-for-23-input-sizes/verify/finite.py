"""Finite tests on words, groups, joins and restricted terminal circuits.

These routines do not import the network generator. See Sections 2–6.
"""
from functools import cache
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


def legal(n, gates):
    for a, b in gates:
        require(type(a) is type(b) is int and 0 <= a < b < n, "illegal", n, a, b)
    return gates


def data(name, n):
    raw = (ROOT / "data" / (name + ".json")).read_bytes()
    return legal(n, list(map(tuple, json.loads(raw))))


def run(bits, gates):
    x = list(bits)
    for a, b in gates:
        x[a], x[b] = x[a] & x[b], x[a] | x[b]
    return x


def sorts(bits, gates):
    y = run(bits, gates)
    for i in range(1, len(y)):
        require(not (y[i-1] & ~y[i]), "inversion", i-1)


def local(group, gates):
    idx = {w: i for i, w in enumerate(group)}
    return tuple((idx[a], idx[b]) for a, b in gates)


@cache
def line(n, gates):
    require(0 < n <= 24, "line length", n)
    words = []
    for i in range(n):
        block = ((1 << (1 << i)) - 1) << (1 << i)
        for j in range(i+1, n):
            block |= block << (1 << j)
        words.append(block)
    sorts(words, gates)


def separate(groups, gates):
    owner = {w: k for k, group in enumerate(groups) for w in group}
    chunks = [[] for _ in groups]
    for a, b in gates:
        require(owner[a] == owner[b], "group crossing")
        chunks[owner[a]].append((a, b))
    return [local(group, c) for group, c in zip(groups, chunks)]


def lines(groups, gates):
    for wires, part in zip(groups, separate(groups, gates)):
        line(len(wires), part)


def packed(values, width):
    """Bit t of the returned integer i is bit i of values[t]."""
    buf = [bytearray((len(values)+7)//8) for _ in range(width)]
    for t, x in enumerate(values):
        while x:
            b = x & -x
            buf[b.bit_length()-1][t//8] |= 1 << (t%8)
            x -= b
    return [int.from_bytes(b, "little") for b in buf]


def image(gates):
    states = set(range(65536))
    for a, b in legal(16, gates):
        states = {x ^ (1 << a) ^ (1 << b) if x >> a & 1 and not (x >> b & 1) else x
                  for x in states}
    return sorted(states)


def small_blocks(n):
    gates = data(f"S{n}", n)
    blocks = [[] for _ in range(n//16)]
    fixed = set()
    suffix = []
    for a, b in gates:
        if a//16 == b//16 and not fixed.intersection((a, b)):
            blocks[a//16].append((a%16, b%16))
        else:
            fixed.update((a, b))
            suffix.append((a, b))
    states = list(map(image, blocks))
    words = [sum(x << (16*j) for j, x in enumerate(v)) for v in product(*states)]
    require(len(words) == {32: 1764, 48: 91125}[n], "product")
    sorts(packed(words, n), suffix)
    print("line", n, "block images", list(map(len, states)), "tests", len(words))
    return gates


def lanes():
    g = data("S64", 64)
    first = [(i, i + s) for s in (1, 2) for i in range(64) if i & s == 0]
    common = [(a//4, b//4) for a, b in g[64:192:4]]
    require(g[:192] == first + [(4*a+j, 4*b+j) for a, b in common for j in range(4)],
            "64 prefix")
    pool = image(common)
    require(len(pool) == 185, "lane images")

    @cache
    def allowed(t, high):
        choices = [x for x in pool if (x & t) == (t if high else x)]
        return len(choices), packed(choices, 16)

    buf = [bytearray() for _ in range(64)]
    count = 0
    for a, b in product(pool, repeat=2):
        m, lower = allowed(a & b, False)
        k, higher = allowed(a | b, True)
        count += m*k
        mask = (1 << (m*k)) - 1
        row = (1 << k) - 1
        for i in range(16):
            # The outer index chooses the lower lane and the inner the higher.
            u = lower[i]
            cols = (row * sum(((u >> j) & 1) << (j*k) for j in range(m)),
                    mask * (a >> i & 1), mask * (b >> i & 1), (mask//row)*higher[i])
            for j, value in enumerate(cols):
                buf[4*i+j].extend(value.to_bytes((m*k+7)//8, "little"))
    require(count == 9780875, "lane count")
    sorts([int.from_bytes(x, "little") for x in buf], g[192:])
    print("line 64 lane images", len(pool), "tests", count)
    return g


def ideals(cells, gates):
    # Along row-major order, a zero is legal exactly below the current column limit.
    values = []

    def visit(i, limit, word):
        if i == len(cells):
            values.append(word)
            return
        c = cells[i][1]
        if c < limit:
            visit(i+1, limit, word)
        visit(i+1, min(limit, c), word | (1 << i))

    visit(0, 1+max(c for _, c in cells), 0)
    sorts(packed(values, len(cells)), gates)
    return len(values)


def residues(columns, g):
    # Independent column lengths before the row sorts. A superset is enough.
    states = {(0,)*g}
    for col in columns:
        states = {tuple(x + (k+g-1-j)//g for j, x in enumerate(v))
                  for v in states for k in range(len(col)+1)}
    return states


def joint(widths, swap):
    # swap=True gives twice the row parity plus the column parity.
    states = {(0, (0, 0, 0, 0))}
    for i in reversed(range(len(widths))):
        increments = []
        delta = [0]*4
        for j in range(widths[i]+1):
            increments.append(tuple(delta))
            q = 2*(i%2) + j%2 if swap else i%2 + 2*(j%2)
            delta[q] += 1
        states = {(t, tuple(map(int.__add__, v, increments[t])))
                  for k, v in states for t in range(k, widths[i]+1)}
    return {v for _, v in states}


def join_test(n, groups, states, gates):
    require(sorted(w for group in groups for w in group) == list(range(n)), "partition")
    vectors = sorted(states)
    words = [0]*n
    for q, group in enumerate(groups):
        buckets = [0]*(len(group)+1)
        for t, z in enumerate(vectors):
            require(0 <= z[q] <= len(group), "count")
            buckets[z[q]] |= 1 << t
        value = 0
        for i, w in enumerate(group):
            value |= buckets[i]
            words[w] = value
    sorts(words, gates)
    return len(vectors)


def staggered(n, gates, g, colsort=None):
    # SortForge's 96-wire sorter and the optional original 192-wire line.
    rows = [[16*(i//4)+4*j+i%4 if g == 4 else 8*(i//2)+2*j+i%2
             for j in range(4)] for i in range(n//4)]
    cols = list(zip(*rows))
    start = 4*(346 if g == 4 else 120)
    if colsort is None:
        lines(cols, gates[:start])
    else:
        for piece in separate(cols, gates[:start]):
            require(piece == tuple(colsort), "prior line")
    groups = [list(range(j, n, g)) for j in range(g)]
    end = start + 193*g
    for part in separate(groups, gates[start:end]):
        lines([range(j, j+4) for j in range(0, 48, 4)], part[:60])
        require(ideals(list(product(range(12), range(4))), part[60:]) == 1820, "12 by 4")
    total = join_test(n, groups, residues(cols, g), gates[end:])
    print("auxiliary", n, "columns", n//4, "per group 1820, join", total)
    return gates


def small_sorters():
    s = {16: data("S16", 16), 32: small_blocks(32), 48: small_blocks(48), 64: lanes()}
    line(16, tuple(s[16]))
    s[96] = staggered(96, data("S96", 96), 2)
    return s


def direct(n):
    file, = (ROOT / "networks/small").glob(f"Sort_{n}_*.json")
    obj = json.loads(file.read_bytes())
    gates = legal(n, list(map(tuple, obj["nw"])))
    require((obj["n"], obj["size"]) == (n, len(gates)), "metadata")
    return gates, obj


def grid(n):
    gates, obj = direct(n)
    stagger = n in (100, 112)
    info = obj["stagger" if stagger else "grid"]
    w = 8 if stagger else 16
    layout = info["layout"] if stagger else list(range(n))
    require(sorted(layout) == list(range(n)) and all(type(x) is int for x in layout),
            "wire names")
    rows = [layout[i:i+w] for i in range(0, n, w)]
    cols = [layout[j::w] for j in range(w)]
    require(all(sorted(x) == x for x in rows+cols), "axes")
    stops = [0] + info["ends"]
    require(len(stops) == (6 if stagger else 8) and stops == sorted(stops)
            and stops[-1] == len(gates), "stages")
    parts = [gates[i:j] for i, j in zip(stops, stops[1:])]
    lines(cols, parts[0])
    lines(rows, parts[1])
    cells = [(i, j) for i, row in enumerate(rows) for j in range(len(row))]
    sizes = []
    groups = []
    for q, piece in enumerate(parts[2:-1]):
        group = [(i, j) for i, j in cells if i%2 + (0 if stagger else 2*(j%2)) == q]
        wires = [rows[i][j] for i, j in group]
        groups.append(wires)
        sizes.append(ideals(group, local(wires, piece)))
    states = residues(cols, 2) if stagger else joint(list(map(len, rows)), False)
    count = join_test(n, groups, states, parts[-1])
    print("grid", n, "stages", list(map(len, parts)), "ideals", sizes, "join", count)
    return gates


def flip(n, gates):
    return [(n-1-b, n-1-a) for a, b in gates]


def low_part(gates, w):
    # A selected comparison can move past every later unselected comparison.
    blocked = set()
    before, after = [], []
    for a, b in reversed(gates):
        if b < w and a not in blocked and b not in blocked:
            after.append((a, b))
        else:
            blocked.update((a, b))
            before.append((a, b))
    return before[::-1], after[::-1]


@cache
def shapes(h, m, limit):
    words = []

    def emit(prefix, cap, left):
        words.append(prefix)
        if len(prefix) < h:
            for r in range(1, min(left, cap)+1):
                emit(prefix+(r,), r, left-r)

    emit((), m, limit-1)
    return words


def endpoints(h, m, layout, w, old, new):
    """Test equality on both windows. new need not inherit the old cuts."""
    n = h*m
    require(0 < 2*w <= n and len(layout) == n, "width")
    require(sorted(layout) == list(range(n))
            and all(a+b == n-1 for a, b in zip(layout, reversed(layout))), "rotation")

    def split(gates):
        t, low = low_part(legal(n, gates), w)
        body, high = low_part(flip(n, t), w)
        return flip(n, body), low, high

    body, left, right = split(old)
    rest, low, high = split(new)
    require(body == rest, "bodies differ")
    profiles = shapes(h, m, w)
    bits = {}
    for t, rows in enumerate(profiles):
        for i, r in enumerate(rows):
            for j in range(r):
                u = layout[i*m+j]
                if u not in bits:
                    bits[u] = bytearray((len(profiles)+7)//8)
                bits[u][t//8] |= 1 << (t%8)
    mask = (1 << len(profiles)) - 1
    x = [mask]*n
    for u, b in bits.items():
        x[u] = mask ^ int.from_bytes(b, "little")
    for prefix, first, last in [(body, left, low), (flip(n, body), right, high)]:
        part = run(x, prefix)[:w]
        require(run(part, first) == run(part, last), "end failed", h, m, w)
    print("windows", h, m, w, "per end", len(profiles), "lengths",
          len(left), len(right), "to", len(low), len(high))
    return new


def seed(h):
    # Parity groups are interleaved. For 12 rows the bit roles are exchanged.
    n = h*16
    m = n//4
    join = data(f"J{h//2}", n)
    count = join_test(n, [range(i, n, 4) for i in range(4)], joint([16]*h, h != 12), join)
    sub = data(f"Y{h//2}", m)
    total = ideals(list(product(range(h//2), range(8))), sub)
    print("seed", n, "ideals", total, "joint", count, "join length", len(join))
    if h == 12:
        return [(4*a+i, 4*b+i) for i in range(4) for a, b in sub] + join
    groups = []
    for i in (3, 2, 1, 0):
        block = sub if i >= (2 if h == 14 else 3) else flip(m, sub)
        groups.extend((4*a+i, 4*b+i) for a, b in block)
    old = groups + join
    pos = [32*(i//2)+4*(j//2)+2*(i%2)+j%2 for i in range(h) for j in range(16)]
    if h == 16:
        return endpoints(h, 16, pos, 37, old, data("M16", n))
    net, _ = direct(224)
    lines([pos[j::16] for j in range(16)], net[:816])
    lines([pos[i:i+16] for i in range(0, n, 16)], net[816:1656])
    endpoints(h, 16, pos, 41, old, net[1656:])
    return net

