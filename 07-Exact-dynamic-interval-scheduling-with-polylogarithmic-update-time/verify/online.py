"""Exercise the public API and compare all prefixes with independent oracles.

The keys in device.workload are logical job names. They never enter the
public request stream. The shadow registry computes the expected handles
and supplies only previously returned live handles to the delete command.
"""
from device import LIMIT, workload
from physical import ROOT, static, exhaustive, embed
import argparse
import subprocess


def streams(long):
    yield from workload(long)
    # Sparse capacity, including a value beyond machine-sized integers.
    # A linear scan of the declared capacity would not finish.
    for bound in (2**12, 2**31 + 5, 2**95 + 13):
        yield bound, {}, [(3, 0, 1), (7, -1, 0), (0, -1, 0), (1, 1, 2),
                          (3,), (7,), (0,), (1,)] * 3
    # After full drainage, recycle all positions in a nontrivial permutation.
    for n in ([2, 4, 9, 16, 24] if long else [2, 9]):
        start = {i: (i, i+2) for i in range(n)}
        order = list(range(0, n, 2)) + list(range(1, n, 2))
        ops = []
        for r in range(3):
            ops.extend((k,) for k in order)
            ops.extend((k, k-r, k+1) for k in reversed(range(n)))
            order.reverse()
        yield n, start, ops


def check(long):
    lines, oracle = [], []
    count = edits = brute = recycled = reset = 0
    for j, (n, base, ops) in enumerate(streams(long)):
        count += 1
        live = {k: (embed(x, j), embed(y, j)) for k, (x, y) in base.items()}
        handles = {k: i for i, k in enumerate(base)}
        top = m = len(handles)
        free = []
        for t, op in enumerate([None]+ops):
            returned = n  # diagnostic encoding of no handle
            if op is None:
                line = ["init", n]
                for coords in live.values():
                    line.extend(coords)
            else:
                edits += 1
                reset += t % n == 0
                k = op[0]
                if len(op) == 1:
                    old = handles.pop(k)
                    free.append(old)
                    del live[k]
                    line = ["-", old]
                else:
                    assert k not in live and len(live) < n
                    if free:
                        returned = free.pop()
                        recycled += 1
                    else:
                        returned = top
                        top += 1
                    assert returned < n and returned not in handles.values()
                    handles[k] = returned
                    live[k] = embed(op[1], j), embed(op[2], j)
                    line = ["+", *live[k]]
            jobs = list(live.values())
            optimum = static(jobs)
            if len(live) <= 8:
                assert exhaustive(jobs) == optimum
                brute += 1
            cells = sorted((handles[k], x, y) for k, (x, y) in live.items())
            lines.append(" ".join(map(str, line)))
            oracle.append((n, m, t, returned, optimum, top, free[::-1], cells))
    run = subprocess.run(["lake", "env", "lean", "-Dexperimental.module=true", "--trust=0", "-j2", "-M4096",
                          "-DwarningAsError=true", "--run", "../verify/OnlineCheck.lean"],
                         cwd=ROOT, text=True, input="\n".join(lines)+"\n",
                         capture_output=True)
    if run.returncode:
        raise RuntimeError(run.stderr + run.stdout[-1200:])
    rows = run.stdout.splitlines()
    assert len(rows) == len(oracle), (len(rows), len(oracle), rows[:1])
    total = hi_peak = hi_edit = hi_init = 0
    for i, (line, spec) in enumerate(zip(rows, oracle)):
        n, m, t, expected, optimum, top, free, cells = spec
        fields = line.split()
        a, ans, work, peak, disposal, age, p, z = map(int, fields[:8])
        stack = list(map(int, fields[8:8+z]))
        registry = [tuple(map(int, x.split(","))) for x in fields[8+z:]]
        assert (a, ans, age, p, stack, registry) == (expected, optimum, t%n, top, free, cells), (i, lines[i], spec, line)
        assert p <= n and z + len(cells) == p
        if not t:
            total = 0
            hi_init = max(hi_init, work)
        else:
            hi_edit = max(hi_edit, work)
        hi_peak = max(hi_peak, peak)
        total += work
        depth = n.bit_length()+1
        assert total+disposal <= LIMIT*depth*(m+1)+LIMIT*depth**3*t+2*m+3+4*t
        assert 4096*disposal <= peak <= 8*LIMIT*n
    print(f"public streams={count} edits={edits} DP={len(rows)} exhaustive={brute}"
          f" reused={recycled} resets={reset} maxPeak={hi_peak} maxOpen={hi_init} maxEdit={hi_edit}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--extended", action="store_true")
    check(parser.parse_args().extended)
