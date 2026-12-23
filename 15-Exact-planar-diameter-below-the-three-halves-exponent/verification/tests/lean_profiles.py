"""Test the implicit global dictionary and both window counters against explicit arrays."""

from argparse import ArgumentParser
from collections import Counter
from random import Random
from subprocess import run


def normalize(row):
    return tuple(v-row[0] for v in row)


def turns(x, y):
    diff = [i-j for i, j in zip(x, y, strict=True)]
    return sorted(diff) != diff and sorted(diff, reverse=True) != diff


def make_case(rng, trial):
    n = rng.randint(1, 24)
    m = rng.randint(1, 18)
    shift = 1 << (80 if trial % 7 == 2 else 7)
    dense = rng.randint(1, n)
    mapping = rng.choices(range(dense), k=n)
    base = [rng.randint(-shift, shift) for _ in range(n)]
    table = []
    for i in range(m):
        row = [rng.randint(-14, 14) for _ in range(dense)]
        s = rng.randint(-shift, shift)
        if trial % 5 == 0:
            table.append([s + j*(i % 3) for j in range(n)])
        else:
            table.append([s+base[j]+row[mapping[j]] for j in range(n)])
    if trial % 5 == 1 and n >= 3 and m >= 2:
        # A failed one-sided test at equal total sum.
        table[0] = [0, 1, 3]+[0]*(n-3)
        table[1] = [0, 3, 1]+[0]*(n-3)
    if m >= 4:
        table[3] = [v+shift for v in table[2]]
    rows = []
    anchors = []
    classes = []
    rest = []
    for i in range(m):
        if trial % 5 == 0 or i < 2:
            ids = [i]
        elif i == m-1:
            ids = [0, 0]
        else:
            ids = rng.choices(range(m), k=rng.randint(1, 8))
        starts = [rng.randint(-15, 15)-table[j][0] for j in range(m)]
        if trial % 6 == 1:
            starts = [-row[0] for row in table]
        rest.extend([len(ids), *ids, *starts])
        cols = [[table[j][h] for j in ids] for h in range(n)]
        classes.append(len(set(map(normalize, cols))))
        rows.append([min(table[j][h]+starts[j] for j in ids) for h in range(n)])
        anchors.append(normalize(table[ids[0]]))
    short = [i for i in range(n-1) if rng.randint(0, 4)]
    near = [i for i in short if rng.randint(0, 2)]

    def counter(indices):
        diff = [[r[i+1]-r[i] for i in indices] for r in rows]
        bound = max(sum(map(abs, v)) for v in diff)+trial % 4
        width = rng.randint(1, max(1, bound*2))
        return bound, width, [(bound-sum(v))//width for v in diff]

    b, J, outer = counter(short)
    c, F, inner = counter(near)
    D = rng.randint(1, 3)
    strings = [normalize(v) for v in rows]
    ordered = sorted(set(strings))
    heavy = [x for x, count in Counter(strings).items() if count >= D]
    data = [m, n, D, b, J, c, F, len(short), *short, len(near), *near, *sum(table, []), *rest]
    expected = []
    stats = Counter()
    stats['new rows'] = len(ordered)
    stats['hits'] = m-len(ordered)
    for i, x in enumerate(strings):
        keep = x in heavy and not any(turns(x, y) for y in heavy)
        stats['kept' if keep else 'exceptional'] += 1
        stats['duplicate columns'] += n-classes[i]
        expected.extend([int(keep), outer[i]+inner[i], ordered.index(x), rows[i][0], classes[i]])
        y = strings[(i+1) % m]
        v = anchors[(i+1) % m]
        for j in range(1, n+1):
            discrepancy = sum(y[:j])-sum(v[:j])
            support = min(y[h]-x[h] for h in range(j))
            equal = x[:j] == y[:j]
            if not equal and sum(x[:j]) == sum(y[:j]):
                stats['unequal equal-sum prefixes'] += 1
            if not equal and support >= 0:
                stats['unequal dominated prefixes'] += 1
            stats['prefix checks'] += 1
            expected.extend([x[j-1], discrepancy, support, int(equal)])
    return data, len(ordered), expected, stats


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--executable', required=True)
    parser.add_argument('--cases', type=int, default=100)
    parser.add_argument('--seed', type=int, default=875225)
    args = parser.parse_args()
    rng = Random(args.seed)
    stats = Counter()
    tests = [make_case(rng, i) for i in range(args.cases)]
    message = ''.join(' '.join(map(str, row))+'\n' for row, *_ in tests)
    result = run([args.executable], input=message, check=True, stdout=-1, text=True)
    for trial, (test, line) in enumerate(zip(tests, result.stdout.splitlines(), strict=True)):
        data, count, expected, changes = test
        actual, work, bound, *values = map(int, line.split())
        assert actual == count and 0 < work <= bound, (trial, actual, count, work, bound)
        assert values == expected, (trial, data, values, expected)
        stats += changes
    print('Profile tests passed', args.seed, args.cases, dict(stats))


if __name__ == '__main__':
    main()
