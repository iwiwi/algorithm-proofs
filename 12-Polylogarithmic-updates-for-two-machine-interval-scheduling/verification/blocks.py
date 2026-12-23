"""Check the static two-input summary independently of the dynamic data structure."""

from bisect import bisect_right
from heapq import merge
from itertools import combinations, combinations_with_replacement
from random import Random

from reference import residual, scalar


def sample(period, jobs):
    cuts = [0] + [c for l, r in jobs for c in (l, l+1, r, r+1)]
    tape = [(r*period, l) for l, r in jobs]
    return [(c, scalar(period, tape, c), residual(period, tape, c, c))
            for c in sorted(cuts)]


def interpolate(period, row, x):
    u, f, g = row
    turns, r = divmod(x, period)
    assert u <= r
    return tuple(y + turns*period + (r-u if y % period == u else 0)
                 for y in (f, g))


def scan(period, table, arguments):
    """Read a nondecreasing list of inputs spanning at most one turn."""
    assert arguments[-1]-arguments[0] <= period
    previous, i = -1, 0
    for x in arguments:
        r = x % period
        if r < previous:
            i = 0
        while i+1 < len(table) and table[i+1][0] <= r:
            i += 1
        yield interpolate(period, table[i], x)
        previous = r


def combine(period, a, b):
    u, g = a
    w, h = b
    return u, min(g + w-u, h) if (u-w) % period == 0 else w


def join(period, left, right):
    """Compute the four compositions by ordered scans of sample rows."""
    cuts = [c for c, _, _ in merge(left, right[1:], key=lambda row: row[0])]
    f, g = zip(*scan(period, left, cuts))
    return [(x, *combine(period, a, b))
            for x, a, b in zip(cuts, scan(period, right, f), scan(period, right, g))]


def check(period, jobs, i, j, arguments):
    a, b, c = (sample(period, s) for s in (jobs[:i], jobs[i:j], jobs[j:]))
    table = sample(period, jobs)
    assert len(table) == 4*len(jobs)+1
    assert join(period, a, join(period, b, c)) == table
    assert join(period, join(period, a, b), c) == table
    tape = [(r*period, l) for l, r in jobs]

    def read(x):
        index = bisect_right(table, x % period, key=lambda row: row[0])
        return interpolate(period, table[index-1], x)

    for p, x in arguments:
        assert combine(period, read(p), read(x)) == (
            scalar(period, tape, p), residual(period, tape, p, x))


def main():
    rng = Random(719401)
    kinds = list(combinations((0, 1, 5, 7, 10), 2))
    blocks = pairs = 0
    for n in range(6):
        for jobs in combinations_with_replacement(kinds, n):
            jobs = sorted(jobs, key=lambda j: j[1])
            i = rng.randrange(n+1)
            j = rng.randrange(i, n+1)
            check(11, jobs, i, j, ((p-22, x+33) for p in range(11) for x in range(11)))
            blocks += 1
            pairs += 121
    # Arbitrary order, very large gaps, duplicate jobs and integral translations.
    for _ in range(600):
        period = rng.choice((2, 7, 19, 2**90+123))
        n = rng.randrange(2, 22)
        jobs = []
        for _ in range(n):
            l = rng.randrange(period-1)
            jobs.append((l, rng.randrange(l+1, period)))
        jobs.append(rng.choice(jobs))
        i, j = sorted(rng.sample(range(n+2), 2))
        probes = [rng.randrange(-20*period, 20*period) for _ in range(40)]
        check(period, jobs, i, j, zip(probes[::2], probes[1::2]))
        pairs += len(probes)//2
        blocks += 1
    print(f"Both parenthesizations and direct scans agree for {blocks} blocks and {pairs} pairs")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please enable Python assertions.")
    main()
