"""Stream a fixed network as text or as pairs of little-endian uint32 values.

Python 3.9 or newer. No packages or searches. See the paper and THIRD_PARTY.md
for the construction, including the SortForge and Young Merge ingredients.
"""
import argparse
from functools import cache
import json
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
WIDTHS = (100, 112, 128, 192, 200, 208, 224, 240, 512, 761, 768, 1024,
          1536, 2048, 3072, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288)
REBUILT = (761, 768, 1536, 3072, 8192, 16384, 262144, 524288)


def read(name):
    return list(map(tuple, json.loads((DATA / (name + ".json")).read_bytes())))


def reverse(n, gates):
    return [(n - 1 - b, n - 1 - a) for a, b in gates]


def cut(gates, w):
    live = set(range(w))
    body, tail = [], []
    for e in reversed(gates):
        if e[0] in live and e[1] in live:
            tail.append(e)
        else:
            body.append(e)
            live.difference_update(e)
    return body[::-1], tail[::-1]


def change(n, gates, key):
    spec = json.loads((DATA / f"tail{key}.json").read_bytes())
    w = spec["width"]
    prefix = cut(gates, w)[0]
    body = cut(reverse(n, prefix), w)[0]
    t = list(map(tuple, spec["gates"]))
    return reverse(n, body) + t + reverse(n, t)


def scatter(gates, count):
    for q in range(count):
        for a, b in gates:
            yield count*a + q, count*b + q


def axes(h, w, column, row, pos):
    for j in range(w):
        for a, b in column:
            yield pos(a, j), pos(b, j)
    for i in range(h):
        for a, b in row:
            yield pos(i, a), pos(i, b)


def merge(g, rows, gap):
    """Periodic merge of g interleaved sorted lists with bounded skew."""
    if g == 2:
        while gap > 1:
            gap //= 2
            for i in range(rows - gap):
                yield 2*i + 1, 2*(i + gap)
    else:
        while gap > 1:
            if gap == 2:
                pattern = [(2, 4), (3, 5), (1, 2), (3, 4)]
                gap = 1
            else:
                pattern = [(2, 8), (3, 9), (1, 4), (3, 6),
                           (3, 8), (2, 4), (3, 5), (3, 4)]
                gap //= 4
            for a, b in pattern:
                shift = gap * (b // 4)
                for i in range(rows - shift):
                    yield 4*i + a, 4*(i + shift) + b%4


def position(i, j, transpose=False):
    a, b = i%2, j%2
    return 32*(i//2) + 4*(j//2) + (a + 2*b if transpose else 2*a + b)


def edit12(net, k):
    if k == 4:
        body, t = cut(net, 33)
        t.remove((1, 16))
        t.insert(0, (1, 16))
        t.remove((2, 32))
        t.insert(t.index((16, 32)), (2, 32))
        t.remove((2, 16))
        return body + t
    a, b = (4, 64) if k == 8 else (16, 32)
    t = net.copy()
    t.remove((1, 16))
    t.remove((1, 8 if k == 8 else 4))
    t.insert(t.index((a, b)), (1, b))
    return t


@cache
def narrow(k, old):
    """Merger for 12k rows and 16 columns."""
    if k == 1:
        return list(scatter(read("priorY6" if old else "Y6"), 4)) + read("J6")
    g = 2 if k == 8 else 4
    n = 192*k
    t = list(scatter(narrow(k//g, old), g)) + list(merge(g, n//g, 16))
    for _ in range(2):
        t = reverse(n, edit12(t, k))
    return t


def join(d):
    """Ghaffar's packet schedule on the square of side 2d."""
    n = 4*d*d
    for i in range(1, n - 2*d, 2):
        yield i, i + 2*d - 1

    s = d//2
    while s:
        if s == 4:
            t = read("patch")
            yield from t
            yield from reverse(n, t)
        cap = 0 if s > 4 else (15 if s == 1 else 16)
        for start in range(2*s, n - 2*s, 4*s):
            for a in range(start, start + 2*s):
                if cap <= a and a + 2*s < n - cap:
                    yield a, a + 2*s
        m = n//(2*s)

        def omit(t, j):
            if t%2 or s == 1:
                return False
            if s == 2:
                return t == 0
            return t < s or (t == s and j < s//2)

        for t in range(m-1):
            for j in range(s):
                a = 2*(t*s+j) + 1
                b = a + 2*s - 1
                if cap <= a and b < n - cap:
                    if not omit(t, j) and not omit(m-2-t, s-1-j):
                        yield a, b
        s //= 2


@cache
def square(m, old):
    if m == 16:
        labels = [0]*256
        for i in range(16):
            for j in range(16):
                labels[position(i, j)] = 16*i+j
        t = []
        for a, b in read("M16"):
            labels[a], labels[b] = sorted((labels[a], labels[b]))
            t.append((labels[a], labels[b]))
        return t
    d = m//2
    t = []
    for q in range(4):
        def pos(x):
            return (2*(x//d) + q//2)*m + 2*(x%d) + q%2
        t.extend((pos(a), pos(b)) for a, b in square(d, old))
    t.extend(join(d))
    return change(m*m, t, "G32") if m == 32 and not old else t


@cache
def rectangle(m, k, old):
    if k == 1:
        return read("M16") if m == 16 else square(m, old)
    n = m*m*k
    g = 2 if k in (2, 8) else 4
    t = list(scatter(rectangle(m, k//g, old), g)) + list(merge(g, n//g, m))
    key = n if m == 16 else f"G{m}x{k}"
    return t if old else change(n, t, key)


@cache
def line(n, old):
    if n in (16, 32, 48, 64, 96):
        return read(f"S{n}")
    if n < 256:
        if old and n == 192:
            return read("prior192")
        group = "small" if n != 128 else ("reference" if old else "young")
        path, = (ROOT / "networks" / group).glob(f"Sort_{n}_*.json")
        return list(map(tuple, json.loads(path.read_bytes())["nw"]))
    k = n//256
    pos = lambda i, j: k*position(i//k, j) + i%k
    return list(axes(16*k, 16, line(16*k, old), read("S16"), pos)) + rectangle(16, k, old)


def network(n, old=False):
    if n not in WIDTHS or (old and n not in REBUILT):
        raise ValueError("width unavailable for this construction")
    if n == 761:
        fixed = {256, 264, 272, 280, 288, 320, 368}
        names = iter(range(761))
        labels = [761 if i in fixed else next(names) for i in range(768)]
        for a, b in network(768, old):
            x, y = sorted((labels[a], labels[b]))
            labels[a], labels[b] = x, y
            if y < 761:
                yield x, y
    elif n in (768, 1536, 3072):
        k = n//192
        pos = lambda i, j: k*position(i//k, j, True) + i%k
        yield from axes(12*k, 16, line(12*k, old), read("S16"), pos)
        yield from narrow(k, old)
    elif n <= 4096:
        yield from line(n, old)
    else:
        m = {8192: 32, 16384: 64, 32768: 128}.get(n, 256)
        k = n//(m*m)
        pos = lambda i, j: (i//k*m + j)*k + i%k
        yield from axes(k*m, m, line(k*m, old), line(m, old), pos)
        if m < 256:
            yield from rectangle(m, k, old)
        else:
            yield from scatter(square(256, old), k)
            if k >= 4:
                for j in range(k//4):
                    for a, b in merge(4, m*m, m):
                        yield (k//4)*a + j, (k//4)*b + j
            if k in (2, 8):
                yield from merge(2, n//2, m)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("width", type=int, choices=WIDTHS)
    parser.add_argument("--binary", action="store_true", help="use 8-byte records")
    parser.add_argument("--baseline", action="store_true", help="emit the rebuilt comparison")
    args = parser.parse_args()
    if args.baseline and args.width not in REBUILT:
        parser.error("--baseline is available at " + ", ".join(map(str, REBUILT)))
    if args.binary:
        write = sys.stdout.buffer.write
        pack = struct.Struct("<II").pack
        for pair in network(args.width, args.baseline):
            write(pack(*pair))
    else:
        for pair in network(args.width, args.baseline):
            print(*pair)

