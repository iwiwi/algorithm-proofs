"""Exhaustive and adversarial differential tests, independent of the proof."""

import argparse
from collections import Counter
from itertools import permutations
from random import Random

from accelerated import Accelerated
from guide import Index
from moments import WindowIndex
from oracle import answer
from reporting import Reports


MODES = ("batch", "middle", "quick", "wide")


def all_rectangles(n):
    intervals = [(l, r) for l in range(1, n+1) for r in range(l, n+1)]
    return [(l, r, a, b) for l, r in intervals for a, b in intervals]


def adversarial(n, rng):
    vals = list(range(1, n+1))
    yield vals
    yield vals[::-1]
    yield vals[n//2:] + vals[:n//2]
    yield vals[1::2] + vals[::2]
    yield [i for start in range(0, n, 8) for i in reversed(vals[start:start+8])]
    yield [i for k in range(11) for i in vals[k::11]]
    for _ in range(4):
        yield rng.sample(vals, n)


def batches(n, rng):
    qs = [(1, n, 1, n), (1, n, n, n), (1, 1, n, n), (n, n, 1, 1)]
    for _ in range(20):
        qs.append((1, n, 1, n))
        l, r = sorted(rng.sample(range(1, n+1), 2))
        a, b = sorted(rng.sample(range(1, n+1), 2))
        qs.extend([(l, r, a, b), (l, min(n, l+1), a, b), (l, r, a, a)])
        i = n//8
        qs.append((rng.randint(1, i), rng.randint(n-i, n),
                   rng.randint(1, i), rng.randint(n-i, n)))
    return qs


def examples(n, rng):
    qs = batches(n, rng)
    # Sweep caps, short windows, and rectangles through the root cut.
    d = 1 << ((n+1).bit_length()-1)
    for i in range(1, n+1):
        qs.append((1, n, 1, i))
        qs.append((i, i, n+1-i, n+1-i))
        if d <= n:
            qs.append((rng.randint(1, d), rng.randint(d, n),
                       rng.randint(1, d), rng.randint(d, n)))
    for i in sorted({1, d//2-1, d//2, d//2+1, d-1, d, d+1, n}):
        if 1 <= i <= n:
            qs.extend([(1, i, 1, n), (i, n, 1, i), (i, i, i, i)])
    return qs


def run(p, cases, mode, debug):
    if mode == "reporting":
        index = Reports(p, debug)
    elif mode in ("packet", "collisions"):
        # Tiny rank buckets and wide panels stress the restart logic.
        override = dict(window_bits=3, rank_bits=1) if mode == "collisions" else {}
        index = WindowIndex(p, debug, **override)
    elif mode in ("accelerated", "accelerated-star"):
        index = Accelerated(p, debug, star=mode == "accelerated-star")
    else:
        index = Index(p, mode, debug)
    for q in cases:
        actual = index.ask(q)
        expected = answer(p, q)
        if actual != expected:
            raise AssertionError((p, q, actual, expected, mode))
    return index.stats


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--through", type=int, default=6)
    parser.add_argument("--internal", type=int, default=5,
                        help="Check every active interval and every guide cell up to this n")
    parser.add_argument("--stress", action="store_true")
    parser.add_argument("--mode", choices=MODES + ("star", "accelerated", "accelerated-star", "packet", "collisions", "reporting"),
                        help="Default cycles through batch, middle, quick and wide")
    args = parser.parse_args()
    totals = Counter()
    def add(result):
        count = result.pop("max_clashes", 0)
        if count:
            totals["max_clashes"] = max(totals["max_clashes"], count)
        totals.update(result)

    for n in range(args.through+1):
        cases = all_rectangles(n)
        for i, p in enumerate(permutations(range(1, n+1))):
            add(run(p, cases, args.mode or MODES[i % 4], n <= args.internal))
        print("Exhaustive through", n, dict(totals), flush=True)
    if args.stress:
        rng = Random(20261222)
        for n in (16, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257):
            for i, p in enumerate(adversarial(n, rng)):
                add(run(p, examples(n, rng), args.mode or MODES[i % 4], False))
            print("Stress size", n, dict(totals), flush=True)
    print("All checks passed", dict(totals))


if __name__ == "__main__":
    main()
