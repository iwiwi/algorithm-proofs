"""Check the four layer lists with ordered binary decision diagrams."""
from pathlib import Path

CASES = [(35, 15, 234), (36, 15, 243), (45, 17, 343), (49, 18, 387)]
ORDER45 = [7,21,14,23,0,24,12,15,5,34,8,11,36,1,37,
           25,30,4,27,22,44,16,31,19,42,18,39,29,33,2,
           43,9,32,3,41,35,38,6,28,26,40,10,17,13,20]


def check(path, n, depth, size):
    order = ORDER45 if n == 45 else list(range(n))
    if sorted(order) != list(range(n)):
        raise ValueError("variable order")
    nodes = [(n, 0, 0), (n, 1, 1)]
    ids = {}

    def node(i, lo, hi):
        if lo == hi:
            return lo
        key = (i, lo, hi)
        if key not in ids:
            ids[key] = len(nodes)
            nodes.append(key)
        return ids[key]

    def compare(a, b):
        if a > b:
            a, b = b, a
        if a == b or a == 0:
            return a, b
        if a == 1:
            return b, 1
        if (a, b) not in memo:
            i, x, y = nodes[a]
            j, u, v = nodes[b]
            if i < j:
                u = v = b
            if j < i:
                x = y = a
            p, q = compare(x, u)
            r, s = compare(y, v)
            k = min(i, j)
            memo[a, b] = node(k, p, r), node(k, q, s)
        return memo[a, b]

    wires = [node(order.index(i), 0, 1) for i in range(n)]
    layers = path.read_text(encoding="ascii").splitlines()
    count = 0
    for row in layers:
        used = set()
        for token in row.split():
            i, j = map(int, token.split(","))
            if not 0 <= i < j < n or i in used or j in used:
                raise ValueError("illegal comparison")
            used.update((i, j))
            memo = {}
            wires[i], wires[j] = compare(wires[i], wires[j])
            count += 1
    if len(layers) != depth or count != size:
        raise ValueError("wrong depth or size")

    target = [1] + [0] * n
    for i in reversed(range(n)):
        target = [1] + [node(i, target[k], target[k-1])
                        for k in range(1, n+1)]
    if wires != target[:0:-1]:
        raise ValueError("wrong output function")
    print("BDD OK", n, depth, count, len(nodes))


if __name__ == "__main__":
    data = Path(__file__).resolve().parents[1] / "data"
    for n, d, m in CASES:
        check(data / f"{n}-{d}.net", n, d, m)
