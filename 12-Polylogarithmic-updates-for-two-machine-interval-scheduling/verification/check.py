"""Independent finite tests. Run with Python 3.10 or later and assertions enabled."""

from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

from reference import maps, residual

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "example"))
from tree import Index
import labels


def exhaustive(jobs):
    """Check every subset against all starts using half-open membership."""
    points = {l for l, _ in jobs}
    covers = [sum(1 << i for i, (l, r) in enumerate(jobs) if l <= t < r)
              for t in points]
    best = 0
    for mask in range(1 << len(jobs)):
        if all((mask & bits).bit_count() <= 2 for bits in covers):
            best = max(best, mask.bit_count())
    return best


def greedy(jobs, x=0, y=0):
    """Ordinary time and an explicit count. No lifted functions."""
    ans = 0
    for l, r in sorted(jobs, key=lambda j: j[1]):
        if y <= l:
            y = r
        elif x <= l:
            x, y = y, r
        else:
            continue
        ans += 1
    return ans, (x, y)


def check_listing(tree, height, live, count):
    jobs, visits = labels.listing(tree)
    assert not tree or tree.rope.rank <= height
    assert visits+1 <= 12*labels.listing_size(len(live), len(jobs))
    assert len({j[0] for j in jobs}) == len(jobs) == count
    assert all(live[i] == (l, r) for i, l, r in jobs)
    assert all(a[2] >= b[2] for a, b in zip(jobs, jobs[1:]))
    for _, t, _ in jobs:
        assert sum(l <= t < r for _, l, r in jobs) <= 2
    return jobs


def action_tests():
    intervals = list(combinations(range(5), 2))
    cases = pairs = masks = 0
    for length in range(7):
        for multiset in combinations_with_replacement(intervals, length):
            p = max(5, length)
            tape = sorted((r * p + i, l) for i, (l, r) in enumerate(multiset))
            f, g = maps(p, tape)
            opt = exhaustive(multiset)
            live = dict(enumerate(multiset))
            entries = [t for i, job in live.items() for t in labels.tickets((i, *job))]
            check_listing(labels.build(6, sorted(entries)), 6, live, opt)
            masks += 1 << length
            assert greedy(multiset)[0] == opt == -(f(0) // p + g(0) // p)
            cases += 1
            first_finish = tape[0][0] // p if tape else p
            for x in range(p):
                for y in range(p):
                    u, v = f(x), f(y)
                    if (u - v) % p == 0:
                        v = g(min(x + v - u, y))
                    assert v == residual(p, tape, x, y)
                    if max(x, y) <= first_finish:
                        k, state = greedy(multiset, min(x, y), max(x, y))
                        assert k == -(u // p + v // p)
                        assert state == (min(u % p, v % p), max(u % p, v % p))
                    pairs += 1
    print(f"Actions passed for {cases} multisets, {masks} subsets and {pairs} ordered pairs")


def all_transitions():
    """Euler tour of the graph of four named slots with six possible jobs."""
    kinds = (None, *combinations(range(4), 2))
    empty = (None,) * 4

    def successors(state):
        for i, current in enumerate(state):
            for v in ((None,) if current is not None else kinds[1:]):
                yield state[:i] + (v,) + state[i + 1:]

    edges = {}
    walk = [empty]
    route = []
    while walk:
        x = walk[-1]
        if x not in edges:
            edges[x] = iter(successors(x))
        y = next(edges[x], None)
        if y is None:
            route.append(walk.pop())
        else:
            walk.append(y)
    assert len(edges) == 7 ** 4
    assert len(route) == 1 + 2 * 4 * 6 * 7 ** 3
    return route


def coalescence_tests():
    for m in (2, 3, 7, 13, 29):
        p = 5 * m + 6
        a = [(m, m+1)] + [(i, m+2+i) for i in range(m)]
        b = [(2*m+2, 2*m+3)] + [(m+2+i, 2*m+4+i) for i in range(m)]
        old = a + b
        new = a + [(m+1, 2*m+2)] + b
        for jobs, offset in ((old, 0), (new, 1)):
            f, g = maps(p, sorted((r*p+i, l) for i, (l, r) in enumerate(jobs)))
            for x in range(m):
                assert f(x) == 2*m+3-(2+offset)*p
                assert g(x) == 2*m+4+offset*x-2*p
    print("Coalescing first paths and expanding second paths passed")


def tour_test():
    """Exercise every legal directed edge in one uninterrupted history."""
    route = all_transitions()
    p = 4
    index = Index(p)
    tree = None
    visited = set()
    masks = 0
    assert route[0] == route[-1] == (None,) * 4
    for a, b in zip(route, route[1:]):
        assert (a, b) not in visited
        visited.add((a, b))
        (i,) = (j for j in range(4) if a[j] != b[j])
        assert (a[i] is None) != (b[i] is None)
        if a[i]:
            index.write(a[i][1]*p + i)
        else:
            index.write(b[i][1]*p + i, b[i][0])
        jobs = [job for job in b if job]
        tape = sorted((r*p+j, l) for j, job in enumerate(b) if job for l, r in (job,))
        assert tape == sorted(index.tape.items())
        opt = exhaustive(jobs)
        assert index.answer() == opt
        triple = (i, *(b[i] or a[i]))
        for t in labels.tickets(triple):
            tree, _, _ = labels.change(tree, 6, t, b[i] is not None)
        check_listing(tree, 6, {i: job for i, job in enumerate(b) if job}, opt)
        masks += 1 << len(jobs)
        first, diag = maps(p, tape)
        f, d, w = index.triple()
        for x in range(p):
            assert f(x) == first(x)
            assert d(x) == min(first(x)+p, diag(x))
            assert w(x) == residual(p, tape, 0, x)
    print(f"Tour passed for {len(visited)} edits and {masks} subsets")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please enable Python assertions.")
    action_tests()
    coalescence_tests()
    tour_test()
