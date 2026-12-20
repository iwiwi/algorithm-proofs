#!/usr/bin/env python3
"""Replay the two independent obligations for each published size. Python 3.10+."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / 'data'
BIN = HERE / 'build'


def check(ok, *detail):
    if not ok:
        raise ValueError(detail)


def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter='\t'))


def cost(n, gaps, a):
    check(sorted(a) == list(range(n)), 'bad input permutation')
    count = 0
    for h in gaps:
        for i in range(h, n):
            v = a[i]
            while i >= h:
                count += 1
                if a[i-h] < v:
                    break
                a[i] = a[i-h]
                i -= h
            a[i] = v
    check(a == list(range(n)), 'failed to sort')
    return count


def read(n):
    expected = (DATA / 'optima' / f'{n}.exceptions').read_text()
    entries = [tuple(map(int, r.split())) for r in expected.splitlines()]
    check(entries and len(set(entries)) == len(entries), 'missing or duplicate rows', n)
    t = entries[0][0]
    tables = {}
    for v, *seq in entries:
        check(v == t and seq and seq[-1] == 1 and n > seq[0] and
              seq == sorted(set(seq), reverse=True), 'bad gaps or unequal scores', n)
        tables[tuple(seq)] = v
    sizes = {}
    for r in rows(DATA / 'optima.tsv'):
        if int(r['n']) != n:
            continue
        s = tuple(map(int, r['gaps'].split(',')))
        check(tables.get(s) == int(r['maximum']) and s not in sizes, 'TSV mismatch', n, s)
        sizes[s] = (int(r['expanded']), int(r['peak']))
    check(tables.keys() == sizes.keys(), 'incomplete TSV', n)
    witnesses = (DATA / 'optima' / f'{n}.upper').read_text().splitlines()
    check(len(witnesses) == len(entries), 'missing inputs', n)
    for (v, *seq), r in zip(entries, witnesses):
        score, mask, *a = r.split()
        check(int(score) == v and list(map(int, mask.split(',')))[::-1] == seq,
              'input label', n, seq)
        check(cost(n, seq, list(map(int, a))) == v, 'input score', n, seq)
    return t, expected, sizes


def lower(n, t, expected, cert):
    item, = [r for r in rows(DATA / 'certificates.tsv') if int(r['n']) == n]
    path = cert / f'{n}.bin'
    check(path.stat().st_size == int(item['bytes']), 'size', path.name)
    digest = hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(2**22), b''):
            digest.update(block)
        check(digest.hexdigest() == item['sha256'], 'digest', path.name)
        f.seek(0)
        p = subprocess.run([BIN / 'check', str(n), str(t+1), item['split']], stdin=f,
                           text=True, capture_output=True, check=True)
    check(p.stdout == expected, n, 'not the listed exceptions')
    labels = p.stderr.split()
    check(labels[::2] == 'n threshold tables nodes witnesses exceptions'.split(), n, labels)
    m, target, total, nodes, count, left = map(int, labels[1::2])
    check((m, target, total, nodes, count, left) ==
          (n, t+1, 2**(n-2), int(item['nodes']), int(item['witnesses']),
           len(expected.splitlines())), n, 'coverage', labels)
    check(nodes + n*count == int(item['bytes']), n, 'inconsistent stream')
    print(f'  {n}  {total} tables covered, {total-left} excluded at {t+1}', flush=True)


def layer_counts(n, text):
    rank, current, total, peak = n, 1, 0, 0
    for line in text.splitlines():
        if not line.startswith('rank '):
            continue
        match = re.fullmatch(r'rank (\d+) current (\d+) next (\d+) total (\d+)(?: tests \d+)? peak (\d+) elapsed \S+', line)
        check(match, line)
        r, k, new, s, top = map(int, match.groups())
        total += current
        peak = max(peak, current)
        check((r, k, s, top) == (rank, current, total, peak) and new > 0, n, line)
        rank, current = rank-1, new
        if rank == 0:
            check(current == 1, n, 'final set')
            yield (total, peak)
            rank, current, total, peak = n, 1, 0, 0
    check(rank == n, n, 'short search')


def upper(n, t, tables, args):
    for core in sorted({s[-5:] for s in tables}):
        group = [s for s in tables if s[-5:] == core]
        cuda = args.cuda and core[1:] == (11, 9, 4, 1)
        exe = BIN / ('mapcard' if cuda else 'bounded')
        env = os.environ.copy()
        for var in ('PRICES', 'CAP', 'BOUND_VERIFY'):
            env.pop(var, None)
        env.update(TMPDIR=str(BIN),
                   CUDA_CACHE_PATH=str(BIN/'cuda'), OMP_WAIT_POLICY='PASSIVE')
        env.setdefault('OMP_NUM_THREADS', '4')
        if cuda:
            env['CAP'] = str(args.capacity)
            if args.compare_forward:
                env['BOUND_VERIFY'] = '1'
        if core[0] != 26:
            env['PRICES'] = str(DATA / 'prices' / f'{n}-{core[0]}')
        tasks = ''.join(f"{t} {','.join(map(str, s[:-5])) or '-'}\n" for s in group)
        cmd = [exe, '0', str(n), *map(str, core)]
        p = subprocess.run(cmd, check=False, text=True, capture_output=True, env=env, input=tasks)
        if p.returncode:
            sys.stderr.write(p.stderr)
            p.check_returncode()
        if cuda and args.compare_forward:
            sizes = re.findall(r'^verified (\d+) entries of width ([48])$', p.stderr, re.M)
            check(len(sizes)==2 and sizes[0][0]==sizes[1][0] and
                  [s[1] for s in sizes] == ['8', '4'], 'forward cross-check', n, sizes)
            print(f'  {n}  g={core[0]}  compared {sizes[0][0]} projection cells', flush=True)
        lines = p.stdout.splitlines()
        counts = list(layer_counts(n, p.stderr))
        check(len(lines) == len(group) == len(counts), n, 'incomplete reverse result')
        for s, line, actual in zip(group, lines, counts):
            check(line.split() == [str(t), ','.join(map(str, s[::-1]))], 'upper', n, s, line)
            check(actual == tables[s], n, s, 'state counts', actual, tables[s])
            print(f"  {n}  max {t}  {','.join(map(str, s))}  expanded {actual[0]}  peak {actual[1]}", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('sizes', nargs='*', type=int, help='default 48 through 74')
    p.add_argument('--cert', type=Path, default=HERE.parent/'cert', help='directory with the 27 binary files')
    p.add_argument('--cuda', action='store_true', help='use CUDA where applicable')
    p.add_argument('--compare-forward', action='store_true',
                   help='also compute and compare every CUDA projection cell on the CPU')
    p.add_argument('--capacity', type=int, default=120_000_000, help='CUDA layer capacity')
    p.add_argument('--part', choices=('both', 'lower', 'upper', 'inputs'), default='both')
    a = p.parse_args()
    if a.compare_forward:
        a.cuda = True
    check(0 < a.capacity <= 600_000_000, 'capacity')
    sizes = a.sizes or range(48, 75)
    check(len(set(sizes)) == len(sizes) and set(sizes) <= set(range(48, 75)), 'invalid sizes')
    k = 0
    for n in sizes:
        t, expected, tables = read(n)
        if a.part in ('both', 'lower'):
            lower(n, t, expected, a.cert)
        if a.part in ('both', 'upper'):
            upper(n, t, tables, a)
        k += len(tables)
        print(f'{n}  {t}  {len(tables)} attaining inputs checked  [{a.part}]', flush=True)
    print(f'{len(sizes)} sizes, {k} tables checked  [{a.part}]', flush=True)


if __name__ == '__main__':
    main()

