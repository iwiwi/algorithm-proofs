"""Replay small-scale instances. The high call in the splice test uses a reference mode."""
from collections import Counter
import random
import sys


def listing():
    lines = iter(sys.stdin.read().splitlines())
    out = {}
    for kind in ("build2", "build4", "query", "dispatch", "finish"):
        name, size = next(lines).split()
        assert name == kind
        code = []
        for _ in range(int(size)):
            op, *args = next(lines).split()
            assert op in ("const", "add", "sub", "mul", "div", "rem", "or", "shr",
                          "load", "store", "le", "halt")
            assert kind.startswith("build") or op != "store"
            code.append((op, *map(int, args), *([0] * (3 - len(args)))))
        out[kind] = code
    assert next(lines, None) is None
    return out


def simulate(code, n, m, inputs):
    width = 20 * n.bit_length()
    mask = (1 << width) - 1
    r = inputs + [0] * (64 - len(inputs))
    pc = steps = 0
    while True:
        assert 0 <= pc < len(code)
        op, d, x, y = code[pc]
        pc += 1
        steps += 1
        assert steps < 20000000
        if op == "halt":
            return steps, r
        if op == "load":
            r[d] = m[r[x]]
        elif op == "store":
            m[r[d]] = r[x]
        elif op == "le":
            if r[d] <= r[x]:
                pc = y
        elif op == "const":
            r[d] = x & mask
        elif op == "add":
            r[d] = (r[x] + r[y]) & mask
        elif op == "sub":
            r[d] = (r[x] - r[y]) & mask
        elif op == "mul":
            r[d] = (r[x] * r[y]) & mask
        elif op == "div":
            r[d] = r[x] // r[y] if r[y] else 0
        elif op == "rem":
            r[d] = r[x] % r[y] if r[y] else r[x]
        elif op == "or":
            r[d] = r[x] | r[y]
        elif op == "shr":
            r[d] = r[x] >> r[y] if r[y] < width else 0


def check():
    code = listing()
    rng = random.Random(7911)
    print({k: len(v) for k, v in code.items()})
    arrays = intervals = saturated = build_steps = ask_steps = splice_steps = 0
    for n in [8, 9, 12, 15, 16, 17, 23, 31, 32, 33, 63, 64, 65, 127, 128, 129]:
        L = n.bit_length()
        f = 2 if L < 8 else 4
        r = (L // f).bit_length() - 1
        B = 1 << ((L - 3*r - (r-r.bit_length())) // 2)
        top = (1 << (20*L))-1
        pool = [0, 1, top, rng.getrandbits(20*L)]
        for a in [[top]*n, list(range(n)), [rng.choice(pool) for _ in range(n)],
                  [rng.getrandbits(20*L) for _ in range(n)], [0, top]*(n//2)+[0]*(n%2)]:
            arrays += 1
            m = a + [0]*(127*n)
            steps, regs = simulate(code[f"build{f}"], n, m, [n])
            build_steps += steps
            assert regs[0] == 12*n and m[5*n] == B
            m = m[:12*n]
            for start in range(0, 1 << L, B):
                row = 6*n + 3*start
                peak = 0
                cnt = Counter()
                for j in range(start, n):
                    cnt[a[j]] += 1
                    if cnt[a[j]] > peak:
                        if peak < 2*B:
                            assert m[row+peak] == j
                        peak += 1
                assert m[row+2*B] == peak
            pairs = [(l,z) for z in range(1,n+1) for l in range(z)]
            if n > 34:
                pairs = rng.sample(pairs, 150)+[(0,n),(0,1),(n-1,n)]
            for l,z in pairs:
                intervals += 1
                inputs = [n,l,z,12*n]
                counts = Counter(a[l:z])
                best = max(counts.values())
                steps, regs = simulate(code["query"], n, m, inputs)
                ask_steps += steps
                assert counts[regs[0]] == best
                steps, regs = simulate(code["dispatch"], n, m, inputs)
                splice_steps += steps
                x, y = (l//B+1)*B, z//B*B
                if x>y:
                    x = y = l
                assert regs[20:24:2] == [x,y]
                mid = Counter(a[x:y])
                val = max(mid.values(), default=0)
                assert regs[26] == min(2*B,val)
                assert mid[regs[24]] >= regs[26]
                if val >= 2*B:
                    saturated += 1
                    regs[24] = max(k for k,v in mid.items() if v == val)
                    regs[26] = val
                steps, regs = simulate(code["finish"], n, m, regs)
                splice_steps += steps
                assert counts[regs[0]] == best
    assert saturated and saturated < intervals
    print(f"{arrays} arrays, {intervals} intervals, {saturated} saturated")
    print(f"{build_steps} build, {ask_steps} query, {splice_steps} dispatch and finish steps")


if __name__ == "__main__":
    check()
