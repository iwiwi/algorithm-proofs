#!/usr/bin/env python3
"""Evaluate the path formula on each attaining permutation, without search.

This is a small executable example of Section 3. These positive controls
do not give the upper bound for all inputs.
"""
from collections import defaultdict
from pathlib import Path

DATA = Path(__file__).resolve().parents[1] / 'data'


def run(a, h):
    """Sort and count shifts and stopping comparisons in one pass."""
    a = list(a)
    count = 0
    for r in range(h):
        seq = a[r::h]
        for j, x in enumerate(seq):
            shifts = sum(y > x for y in seq[:j])
            count += shifts + (shifts < j)
        a[r::h] = sorted(seq)
    return a, count


def charge(mask, p, h):
    """Track the greatest revealed key through one gap."""
    r = p % h
    a = sum(mask[r:p:h])
    b = sum(mask[r::h])
    assert b >= 1 and mask[p]
    y = mask.copy()
    for j in range(h):
        y[j::h] = sorted(mask[j::h], reverse=True)
    return y, r + (b-1)*h, p//h - a + (a > 0)


def evaluate(n, gaps, a, optimum):
    front = gaps[:-5]
    g, h, *tail = gaps[-5:]
    assert gaps == sorted(set(gaps), reverse=True)
    assert n > gaps[0] and sorted(a) == list(range(n)) and gaps[-1] == 1
    b = list(a)
    for d in front:
        assert g < d and 2*d >= n and n-d <= g
        b, count = run(b, d)
        assert count == n-d
    y, cost_g = run(b, g)
    assert all(y[i] < y[i+d] for d in [*front, g] for i in range(n-d))
    starts = defaultdict(set)
    paired = set()
    for d in front:
        for i in range(n-d):
            q = (i+d) % g
            starts[q].add(i)
            paired.update([i, q])
            assert i < g and i+d+g >= n

    # Put the free chains in the order of Lemma 3.3.
    groups = defaultdict(list)
    for j in range(g):
        if j not in paired:
            groups[len(y[j::g]), j % h].append(j)
    after, cost_h = run(y, h)
    for group in groups.values():
        for level in zip(*(range(j, n, g) for j in group)):
            ordered = sorted((y[p] for p in level), reverse=True)
            for p, x in zip(level, ordered):
                y[p] = x
    assert all(y[i] < y[i+d] for d in [*front, g] for i in range(n-d))
    assert run(y, h) == (after, cost_h)

    # Recover an input spending the maximal amount at gap g for this y.
    b = list(y)
    if 2*g < n:
        for j in range(g):
            cutoff = max((y[i] for i in starts[j]), default=-1)
            u = y[j::g]
            k = max(1, sum(x <= cutoff for x in u))
            assert k < len(u)
            b[j::g] = [u[0], *reversed(u[1:k] + u[k+1:]), u[k]]
    assert all(run(b, d) == (b, n-d) for d in front)
    assert run(b, g) == (y, cost_g)

    # Charge each edge independently in increasing rank order.
    base = sum(n-d for d in [*front, *tail]) + sum(i//g + i//h for i in range(n))
    loss_g = loss_h = excess = 0
    full_tail = [0]*len(tail)
    for rank in range(n):
        p = y.index(rank)
        mask = [v <= rank for v in y]
        if 2*g < n:
            for j, heads in starts.items():
                if p in heads and all(mask[x] for x in heads):
                    assert not mask[range(j, n, g)[-1]]
                    loss_g += sum(mask[j+g::g])
        loss_h += max(0, sum(mask[p % h:p:h]) - 1)
        mask, tip, _ = charge(mask, p, h)
        assert all(mask[i-d] or not mask[i] for d in [g, *front] for i in range(d, n))
        for j, d in enumerate(tail):
            mask, new_tip, spent = charge(mask, tip, d)
            full_tail[j] += spent
            excess += spent - (tip >= d)
            tip = new_tip
        assert tip == rank

    assert cost_g == sum(i//g for i in range(n)) - loss_g
    assert cost_h == sum(i//h for i in range(n)) - loss_h
    for j, d in enumerate(tail):
        after, t = run(after, d)
        assert t == full_tail[j]
    assert base + excess - loss_g - loss_h == optimum
    return base, excess, loss_h, loss_g, optimum


def main():
    if not __debug__:
        raise RuntimeError('use Python without -O or PYTHONOPTIMIZE')
    print('n  K  sum(c)  sum(L)  sum(J)  total  gaps')
    count = 0
    for n in range(48, 75):
        for line in (DATA/'optima'/f'{n}.upper').read_text().splitlines():
            label, gaps, *values = line.split()
            hs = list(reversed(list(map(int, gaps.split(',')))))
            a = list(map(int, values))
            parts = evaluate(n, hs, a, int(label))
            print(n, *parts, ','.join(map(str, hs)), sep='  ')
            count += 1
    assert count == 53
    print('All 53 paths match.')


if __name__ == '__main__':
    main()
