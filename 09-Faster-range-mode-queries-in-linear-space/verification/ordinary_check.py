"""Independent checks of ordinary preparation components, with tiny instances.
Pipe the output of ordinary_emit.lean here. The large branch of the test
listings is just a marker. No test result is used in a Lean proof.
"""
from collections import Counter
from itertools import product
import sys

from fine_check import simulate


def read_program(stream, name):
    header, count = next(stream).split()
    assert header == name
    code = []
    for _ in range(int(count)):
        op, *args = next(stream).split()
        assert op in {"const", "add", "sub", "div", "rem", "or", "shr", "mul",
                      "load", "store", "le", "halt"}
        assert op != "store" or name == "guardBuild"
        code.append((op, *map(int, args), *([0] * (3-len(args)))))
    return code


def guard(stream):
    prep, ask = read_program(stream, "guardBuild"), read_program(stream, "guardAsk")
    runs = requests = tied = 0
    for n in range(1, 32):
        top = (1 << (20 * n.bit_length())) - 1
        for a in [[top]*n, [top-j for j in range(n)],
                  [[0, top, 1, top, 2, 0][j % 6] for j in range(n)]]:
            m = a + [0]*(127*n)
            _, p = simulate(prep, n, m, [n])
            h = p[0]
            assert h == 32*n
            runs += 1
            # Supply the retained prefix and a clean tail once per array.
            m[h:] = [0]*(len(m)-h)
            frozen = m.copy()
            previous = 0
            for i in range(n):
                for length in range(1, n+1):
                    l = (i + previous) % (n+1-length)
                    z = l + length
                    _, out = simulate(ask, n, m, [n, l, z, h])
                    previous = out[0]
                    counts = Counter(a[l:z])
                    peak = max(counts.values())
                    assert counts[previous] == peak and m == frozen
                    tied += sum(value == peak for value in counts.values()) > 1
                    requests += 1
    for n in [32, 33, 64, 65, 1024]:
        for prog in (prep, ask):
            _, regs = simulate(prog, n, [], [n, 0, n, 0])
            assert regs[0] == 777 and regs[4] == regs[5] == 0
    assert tied > 0
    print(f"Guard passed {runs} small preparations, {requests} adaptive requests "
          f"({tied} ties) and 10 upper marker runs.")


def game(r, s, k, rounds):
    state = [0]*r
    log = [0, 0]
    for j in range(rounds+1):
        cost = [[((i+1)*(j+2)*(a+3) + k*(a+i+j)) % 13
                 for a in range(s)] for i in range(r)]

        def choose(weights):
            return min(range(s), key=lambda a: sum(weight*row[a]
                       for weight, row in zip(weights, cost)))

        winner = choose([1 << (x//52) for x in state])
        if j == rounds:
            other = choose([1 << ((k+i) % 4) for i in range(r)])
            return [winner, other] + state + log
        state = [max(0, x-4*(sum(row)//s+1))+row[winner] for x, row in zip(state, cost)]
        log[j] = winner


def code(a, xs):
    # Each absent high digit is 4. Marks occupy positions j+high[j].
    assert len(xs) <= a <= 4
    padded = xs + [8]*(4-len(xs))
    unary = sum(1 << (j+x//2) for j, x in enumerate(padded))
    low = sum((x % 2) << j for j, x in enumerate(xs))
    return ((len(xs)*256 + unary) << a) + low


def fill(a, mask, capacity):
    xs = [j for j in range(8) if mask & (1 << j)]
    count = min(capacity, len(xs)//a)
    tail = xs[count*a:]
    cells = [code(a, xs[j*a:(j+1)*a]) for j in range(count)]
    return [count, code(a, tail)] + cells + [0]*(capacity+2-count)


def packet(mask, threshold, extent, j):
    if j >= extent or mask.count("1") < threshold:
        return 0
    # For the particular axis in the emitter, raw lanes are copied and
    # coded lanes are alternating input coordinates and zeros.
    idx, place = 0, 1
    for bit in reversed(mask):
        j, digit = divmod(j, 4 if bit == "1" else 8)
        if bit == "1" and digit % 2:
            return 0
        idx += (digit//2 if bit == "1" else digit)*place
        place *= 8
    return 7*idx - 3


def main():
    stream = iter(sys.stdin)
    guard(stream)
    games = fills = cells = cleared = 0
    for r, s, k, j in product(range(1,4), range(1,4), range(6), range(3)):
        tag, *raw = next(stream).split()
        assert tag == "G"
        assert list(map(int, raw)) == [r,s,k,j]+game(r,s,k,j)
        games += 1
    for a, m in product(range(1,5), range(256)):
        for n in range(m.bit_count()//a+2):
            if m.bit_count() > (n+1)*a:
                continue
            tag, *raw = next(stream).split()
            assert tag == "F"
            assert list(map(int, raw)) == [a,m,n]+fill(a,m,n)
            fills += 1
    for length in range(3):
        for digits in product("01", repeat=length):
            mask = "".join(digits)
            extent = 8**mask.count("0") * 4**mask.count("1")
            for s, j in product(range(length+2), range(extent+18)):
                tag, bits, *raw = next(stream).split()
                threshold, d, i, value, old = map(int, raw)
                assert tag == "P" and bits == "x"+mask and [threshold,d,i] == [s,extent,j]
                assert value == packet(mask, s, extent, j)
                if j < extent:
                    assert old == value
                else:
                    cleared += old != 0
                cells += 1
    assert next(stream, None) is None and cleared > 0
    print(f"Passed {games} balancing states, {fills} packed fills and {cells} packet cells. "
          f"Cleared {cleared} nonzero extension cells.")


if __name__ == "__main__":
    main()
