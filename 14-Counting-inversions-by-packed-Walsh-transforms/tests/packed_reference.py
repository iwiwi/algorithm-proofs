#!/usr/bin/env python3
"""Independent small checks of digit counting, word streams and cross-batch products."""
from itertools import permutations, product
from functools import lru_cache
from random import Random
import argparse


def direct(a):
    return sum(a[i] > a[j] for i in range(len(a)) for j in range(i + 1, len(a)))


def packed(xs, bits):
    z = 0
    for t, x in enumerate(xs):
        assert 0 <= x < 1 << bits
        z |= x << (bits * t)
    return z


def split(z, bits, size):
    assert 0 <= z < 1 << (bits * size)
    return tuple((z >> (bits * i)) & ((1 << bits) - 1) for i in range(size))


@lru_cache(None)
def plan(ds, arity):
    # Return the stable slots and the count of earlier larger digits within this batch.
    slots = tuple(tuple(i for i, d in enumerate(ds) if d == v) for v in range(arity))
    hist = [0] * arity
    count = 0
    for d in ds:
        count += sum(hist[d+1:])
        hist[d] += 1
    return slots, count


def partition(xs, bits, h, sh, batch):
    arity = 1 << h
    hist = [0] * arity
    out = [[] for _ in range(arity)]
    value = 0
    mask = arity - 1
    for start in range(0, len(xs), batch):
        sub = xs[start:start + batch]
        word = packed(sub, bits)
        ds = tuple((word >> (bits * i + sh)) & mask for i in range(len(sub)))
        slots, delta = plan(ds, arity)
        value += delta
        greater = 0
        for v in range(arity - 1, -1, -1):
            src = slots[v]
            value += len(src) * greater
            greater += hist[v]
            hist[v] += len(src)
            out[v].extend((word >> (i * bits)) & ((1 << bits) - 1) for i in src)
    return out, value


def strip(a, digits, h, batch):
    bits = h * digits
    todo = [a]
    ans = 0
    for d in reversed(range(digits)):
        more = []
        for parent in todo:
            children, delta = partition(parent, bits, h, h * d, batch)
            ans += delta
            more.extend(xs for xs in children if xs)
        todo = more
    return ans


def via_groups(a, digits=2, h=1, batch=3):
    bits = digits * h
    ans = 0
    for shift in range(0, max(a, default=0).bit_length(), bits):
        parents = {}
        for x in a:
            parents.setdefault(x >> (shift + bits), []).append((x >> shift) & ((1 << bits) - 1))
        for xs in parents.values():
            ans += strip(xs, digits, h, batch)
    return ans


def lane_compare(left, right, width):
    """One guard bit per field separates the borrows in a strict unsigned test."""
    lanes = len(left)
    assert lanes == len(right)
    stride = width + 1
    guards = packed([1 << width] * lanes, stride)
    a, b = packed(left, stride), packed(right, stride)
    assert (a | b) & guards == 0
    z = (guards | b) - a
    assert 0 <= z < 1 << (lanes * stride)
    return split(((~z & guards) >> width), stride, lanes)


def patterns(n):
    yield list(range(n))
    yield list(reversed(range(n)))
    yield [i if i % 2 == 0 else n - i for i in range(n)] if n % 2 == 0 else list(range(1,n,2)) + list(range(0,n,2))
    yield [i // 2 if i % 2 == 0 else n - 1 - i // 2 for i in range(n)]
    yield list(range(n // 2, n)) + list(range(n // 2))
    yield sorted(range(n), key=lambda k: bin(k)[2:].zfill(n.bit_length())[::-1])
    yield sorted(range(n), key=lambda k: (k % 7, -k))


def main(maxn):
    assert __debug__
    checked = 0
    for n in range(maxn + 1):
        for a in permutations(range(n)):
            want = direct(a)
            for t in ((2, 1, 3), (1, 2, 2), (3, 1, 8)):
                got = via_groups(a, *t)
                assert got == want, (a, want, got, t)
            checked += 1
    print(f"Checked {checked} permutations through n={maxn}.")
    for a in product(range(4), repeat=6):
        assert via_groups(a, 1, 1, 2) == direct(a)
    print("Checked 4096 sequences with repetitions.")
    for w, lanes in ((1, 6), (2, 3), (3, 2), (4, 2)):
        for v in product(range(1 << w), repeat=2 * lanes):
            x, y = v[:lanes], v[lanes:]
            assert lane_compare(x, y, w) == tuple(int(a > b) for a, b in zip(x, y))
    print("Checked all guard-field comparisons at four small sizes.")
    rng = Random(14387)
    for n in [0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 257, 1001]:
        for a in [*patterns(n), rng.sample(range(n), n)]:
            assert sorted(a) == list(range(n)), a
            want = direct(a)
            assert want < (1 << (2 * (n + 2).bit_length()))
            for d, h, batch in [(1, 1, 1), (3, 1, 3), (2, 2, 7), (2, 3, 13), (4, 3, 31)]:
                assert via_groups(a, d, h, batch) == want, (a, d, h, batch)
    print("Checked extreme orders, boundary sizes, random and partial batches.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--maxn", type=int, default=8)
    main(ap.parse_args().maxn)
