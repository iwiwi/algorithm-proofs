"""Standalone proof of the 1,403-comparator bound. Python 3.9+, no packages."""
from functools import lru_cache
from pathlib import Path
import json, math, sys

def require(condition):
    if not condition:
        raise ValueError("certificate check failed")

def test(bits, gates):
    bits = list(bits)
    for a, b in gates:
        bits[a], bits[b] = bits[a] & bits[b], bits[a] | bits[b]
    require(all((x & ~y) == 0 for x, y in zip(bits, bits[1:])))

def line(wires, gates):
    # Bit j of column i is bit i of input j, for all 2**n inputs.
    n = len(wires)
    mask = (1 << (1 << n)) - 1
    inputs = [mask // ((1 << (1 << i)) + 1) << (1 << i) for i in range(n)]
    test(inputs, ((wires.index(a), wires.index(b)) for a, b in gates))

@lru_cache(None)
def diagrams(h, cap):
    # Pack the h-row family with at most cap zeros in the first row.
    # At h=0 the empty diagram is one test on no wires.
    if not h:
        return 1, ()
    result = [0] * (16 * h)
    count = 0
    for z in range(cap + 1):
        k, rest = diagrams(h - 1, z)
        block = (0,) * z + ((1 << k) - 1,) * (16 - z) + rest
        result = [(x << k) | y for x, y in zip(result, block)]
        count += k
    require(count == math.comb(h + cap, h))
    return count, tuple(result)

def check(file):
    g = json.loads(file.read_bytes())["nw"]
    require(type(g) is list and len(g) == 1403)
    end = [0] * 128
    for a, b in g:
        require(type(a) is int and type(b) is int and 0 <= a < b < 128)
        end[a] = end[b] = 1 + max(end[a], end[b])
    for c in range(16):
        line(range(c, 128, 16), g[19*c:19*(c+1)])
    for r in range(8):
        line(range(16*r, 16*(r+1)), g[304+60*r:304+60*(r+1)])
    n, bits = diagrams(8, 16)
    require(n == 735471)
    test(bits, g[784:])
    print("PASS", file.name, "gates", len(g), "depth", max(end), "diagrams", n)

if __name__ == "__main__":
    default = Path(__file__).resolve().parents[1] / "networks/young/Sort_128_1403_30.json"
    check(Path(sys.argv[1]) if len(sys.argv) == 2 else default)
