"""End-to-end regression on the actual Lean instruction loop.

Run with bash verify/replay.sh --extended. The pressure mode deliberately
alters an internal field, so only the other modes are legal histories.
"""
from physical import ROOT, static, exhaustive, cases, embed
import argparse
import subprocess

LIMIT = 32*4096*10**18


def workload(long):
    yield from cases(long)
    # Alternate full-capacity duplicates, nested jobs and touching runs.
    for n in ([4, 11, 23, 34] if long else [4, 11]):
        base = {i: (-1, 1) for i in range(n)}
        ops = []
        for round_no in range(6):
            for j in range(n):
                k = (j+n//2) % n if round_no % 2 else n-1-j
                l, r = [(-k-2, k+2), (k, k+1), (0, 1)][round_no % 3]
                ops.extend([(k,), (k, l, r)])
        yield n, base, ops
    # Repeated deletion of the current greedy minimum, then the maximum,
    # every round ending with a gap-spanning interval and its duplicate.
    for n in ([3, 8, 18, 37] if long else [3, 8]):
        ops = []
        for _ in range(3):
            ops += [(k, k, k+1) for k in range(n)]
            for k in range(n//2):
                ops += [(k,), (n-1-k,)]
            if n % 2:
                ops += [(n//2,)]
            ops += [(0, -1, n+1), (1, -1, n+1), (1,), (0,)]
        yield n, {}, ops


def check(long, mode):
    pressure = mode == 'forced-counter'
    lines = []
    results = []
    edits = count = streams = forced = 0
    for j, (n, base, ops) in enumerate(workload(long)):
        streams += 1
        m = len(base)
        live = {k: (embed(l, j), embed(r, j)) for k, (l, r) in base.items()}
        depth = ((n-1).bit_length(), n.bit_length(), n.bit_length()+10)[j%3]
        if mode != 'mixed-depth':
            depth = n.bit_length()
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
                          "-M4096", "--run", "../verify/DeviceCheck.lean"],
                         cwd=ROOT, text=True, input="\n".join(lines)+"\n",
                         capture_output=True)
    if run.returncode:
        raise RuntimeError(run.stderr + run.stdout[-1200:])
    rows = run.stdout.splitlines()
    assert len(rows) == len(results), (len(rows), len(results), rows[:1])
    refresh = resets = highCells = highPeak = highWork = maxSteps = 0
    drops = writes = madeTotal = stepsTotal = leasesTotal = retiredTotal = 0
    first = True
    for ix, (row, expect) in enumerate(zip(rows, results)):
        n, d, m, t, force, optimum, vertices, live = expect
        parts = row.split()
        a, work, peak, age, seed, delta, cells, host, sz, steps, high, countW, drop, made, cleared, gone, take, give = map(int, parts[:18])
        jobs = [tuple(map(int, entry.split(","))) for entry in parts[18:]]
        assert jobs == sorted((k, l, r) for k, (l, r) in live.items()), (ix, lines[ix], jobs, live)
        assert (a, age, sz) == (optimum, t%n, vertices), (ix, row, expect)
        assert cells <= 5*(seed+delta)
        assert host <= 2*n+2*(2**min(d, n.bit_length()))
        if t == 0:
            first = False
            total = old = prior = 0
            assert age == delta == drop == gone == 0
        elif not age or not delta:
            assert not delta and drop >= old
            if not age:
                resets += 1
            else:
                refresh += 1
                assert gone == 0
        else:
            assert drop == gone == 0
            assert seed == seed0 and delta > delta0 and cells >= old
        assert not first
        if force:
            assert not delta
        assert old+countW == cells+drop and countW <= 5*steps
        assert prior+made == host+gone+cleared
        assert made <= steps and cleared <= min(prior, steps)
        assert take == give and take <= 1+7*steps
        assert work == steps+countW+drop+gone+2+made+cleared+take+give
        assert peak == 4096*(32+(m if not t else 1)+cells+drop+high+prior+made)
        assert steps <= 256*10**18*n**4
        assert work <= LIMIT*n**4 and peak <= LIMIT*n
        maxSteps = max(maxSteps, steps)
        highCells, highPeak, highWork = max(highCells, cells), max(highPeak, peak), max(highWork, work)
        total += work
        if not pressure:
            assert total+cells+host <= LIMIT*((m+1)*(d+1)+t*(d+1)**3)
        old, prior, seed0, delta0 = cells, host, seed, delta
        stepsTotal += steps
        drops += drop
        writes += countW
        madeTotal += made
        retiredTotal += gone+cleared
        leasesTotal += take
    print(f"mode={mode} streams={streams} edits={edits} DP={len(results)} exhaustive={count}"
          f" resets={resets} pressure={forced} evacuations={refresh} largestArena={highCells}"
          f" maxPeak={highPeak} maxWork={highWork} maxSteps={maxSteps} steps={stepsTotal}"
          f" writes={writes} dropped={drops} hostsCreated={madeTotal}"
          f" hostsRetired={retiredTotal} leases={leasesTotal}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    p = argparse.ArgumentParser()
    p.add_argument("--extended", action="store_true")
    p.add_argument("--mode", choices=['capacity', 'mixed-depth', 'forced-counter'])
    opt = p.parse_args()
    for mode in ([opt.mode] if opt.mode else ['capacity', 'mixed-depth', 'forced-counter']):
        check(opt.extended, mode)
