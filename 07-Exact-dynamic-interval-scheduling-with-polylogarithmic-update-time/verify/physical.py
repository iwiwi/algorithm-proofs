"""Recompute exact optima and check the actual addressed Lean scheduler.

Run with bash verify/replay.sh. The optional pressure mode is separately
labelled and injects a modified allocation counter, outside the legal theorem.
"""
import argparse
from bisect import bisect_right
from itertools import combinations, product
from pathlib import Path
import random
import subprocess

ROOT = Path(__file__).resolve().parents[1]/"lean"
K = 10**18


def static(jobs):
    """Sort by finish, then solve the independent predecessor DP recurrence."""
    order = sorted((r, l) for l, r in jobs)
    ends = [r for r, _ in order]
    best = [0]
    for i, (_, l) in enumerate(order):
        k = bisect_right(ends, l, hi=i)
        best.append(max(best[-1], 1 + best[k]))
    return best[-1]


def exhaustive(jobs):
    for k in range(len(jobs), -1, -1):
        for sub in combinations(jobs, k):
            if all(r <= a or b <= l for (l, r), (a, b) in combinations(sub, 2)):
                return k
    raise AssertionError("empty set is feasible")


def random_case(n, seed, m):
    rng = random.Random(seed)
    initial = {i: (-3*i-1, -3*i+2) for i in range(n//2)}
    live = dict(initial)
    es = []
    for _ in range(m):
        if len(live) == n or (live and rng.randrange(100) < 43):
            k = rng.choice(list(live))
            del live[k]
            es.append((k,))
        else:
            k = rng.choice([i for i in range(n) if i not in live])
            x, y = sorted(rng.sample(range(-n-2, n+3), 2))
            if live:
                a, b = rng.choice(list(live.values()))
                x, y = rng.choice([(x, y)]*3 + [(a, b), (a, a+1), (b, b+1), (a-1, b)])
            live[k] = x, y
            es.append((k, x, y))
    es.extend((k,) for k in list(live))
    return n, initial, es


def cases(long):
    yield 1, {}, []
    yield 1, {}, [(0, -1, 1), (0,)]*9
    yield 8, {5: (-3, 0), 1: (-3, 0), 2: (0, 3)}, [
        (6, -1, 1), (5,), (2,), (5, -3, 0), (2, 0, 3), (6,)]*10
    # Every assignment of three labelled jobs from a tiny endpoint set.
    for x, y, z in product(combinations(range(-1, 3 if long else 2), 2), repeat=3):
        yield 4, {2: x, 0: y, 3: z}, [
            (1, *z), (2,), (2, *y), (0,), (3,), (2,), (1,)]
    # Long abutting chains, deletion in reverse and again in forward order.
    for n in ([7, 17, 32, 65] if long else [7, 17]):
        for d in [-1, 1]:
            chain = [(i, d*i, d*i+1) for i in range(n)]
            yield n, {}, (chain + [(k,) for k in reversed(range(n))]
                          + chain[::-1] + [(k,) for k in range(n)])
        # Alternate a suppressor with its deletion.
        r = 4*n
        base = {i: (i, r+i) for i in range(n-1)}
        yield n, base, [(n-1, n, r-1), (n-1,)]*(n+2)
        # Fixed handle, repeated tombstones, ties and then far-away extrema.
        slide = []
        for i in range(2*n):
            k = i % n
            x = 0 if i % 3 else ((-1)**i)*(n+i)
            slide.extend([(k,), (k, x, x+1)])
        yield n, {k: (0, 1) for k in range(n)}, slide
    for n in ([2, 3, 5, 8, 9, 15, 16, 20, 31, 32, 33, 47] if long else [2, 3, 9, 16, 23]):
        for seed in range(4 if long else 2):
            yield random_case(n, 934562+seed, 160 if long else 65)


def embed(x, i):
    if i % 3 == 0:
        return x
    if i % 3 == 1:
        return (x << 513) + (x**3 << 100) + x
    return x + 2**112 - 7


def check(long, pressure):
    lines = []
    results = []
    edits = count = streams = forced = 0
    for j, (n, base, ops) in enumerate(cases(long)):
        streams += 1
        m = len(base)
        live = {k: (embed(l, j), embed(r, j)) for k, (l, r) in base.items()}
        depth = ((n-1).bit_length(), n.bit_length(), n.bit_length()+10)[j%3]
        vertices = m
        for t, e in enumerate([None]+ops):
            age = t % n
            changed = pressure and age and t % 3 == 1
            if t == 0:
                line = ["init", n, depth]
                for k, (l, r) in live.items():
                    line.extend([k, l, r])
            else:
                edits += 1
                k = e[0]
                assert 0 <= k < n
                if len(e) == 1:
                    del live[k]
                    line = ["-", k]
                else:
                    assert k not in live and len(live) < n
                    l, r = embed(e[1], j), embed(e[2], j)
                    assert l < r
                    live[k] = l, r
                    vertices += 1
                    line = ["+", k, l, r]
                if changed:
                    forced += 1
                    line[0] = "force"
                if not age:
                    vertices = len(live)
            lines.append(" ".join(map(str, line)))
            jobs = list(live.values())
            optimum = static(jobs)
            if len(live) <= 8:
                assert exhaustive(jobs) == optimum
                count += 1
            results.append((n, depth, m, t, changed, optimum, vertices, dict(live)))
    run = subprocess.run(["lake", "env", "lean", "-Dexperimental.module=true", "--trust=0", "-j2", "-DwarningAsError=true",
                          "--run", "../verify/PhysCheck.lean"],
                         cwd=ROOT, text=True, input="\n".join(lines)+"\n",
                         capture_output=True)
    if run.returncode:
        raise RuntimeError(run.stderr + run.stdout[-1200:])
    rows = run.stdout.splitlines()
    assert len(rows) == len(results), (len(rows), len(results), rows[:1])
    refresh = resets = highCells = highPeak = highWork = 0
    old = seed0 = delta0 = 0
    for ix, (row, expect) in enumerate(zip(rows, results)):
        n, d, m, t, force, optimum, vertices, live = expect
        parts = row.split()
        ans, work, peak, age, seed, delta, cells, host, size = map(int, parts[:9])
        jobs = [tuple(map(int, entry.split(","))) for entry in parts[9:]]
        assert jobs == sorted((k, l, r) for k, (l, r) in live.items()), (ix, lines[ix], jobs, live)
        assert (ans, age, size) == (optimum, t%n, vertices), (ix, row, expect)
        assert cells <= 5*(seed+delta)
        assert host <= 2*n+2*(2**min(d, n.bit_length()))
        assert work <= K*n**4 and 128*cells + 256*host <= peak <= K*n
        highCells, highPeak, highWork = max(highCells, cells), max(highPeak, peak), max(highWork, work)
        if t == 0:
            total = 0
            assert delta == 0
        elif not age or not delta:
            assert peak >= 128*(old+cells) and work >= old+cells
            assert not delta
            if not age:
                resets += 1
            else:
                refresh += 1
        else:
            assert seed == seed0 and delta > delta0 and cells >= old and cells-old <= work
        if force:
            assert not delta
        total += work
        if not pressure:
            assert total+cells+host <= K*((m+1)*(d+1)+t*(d+1)**3)
        old, seed0, delta0 = cells, seed, delta
    print(f"mode={'forced-counter' if pressure else 'ordinary'} streams={streams} edits={edits}"
          f" DP={len(results)} exhaustive={count} resets={resets} pressure={forced}"
          f" evacuations={refresh} largestArena={highCells} maxPeak={highPeak} maxWork={highWork}")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--extended", action="store_true")
    opt = p.parse_args()
    check(opt.extended, False)
    check(opt.extended, True)
