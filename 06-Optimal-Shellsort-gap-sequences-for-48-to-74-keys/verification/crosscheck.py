#!/usr/bin/env python3
"""Optional checks of the interval partition and the second pruning test."""
import argparse
import os
from pathlib import Path
import re
import subprocess
from replay import BIN, DATA, check, rows, read


def interval_replay(folder):
    sizes = rows(DATA / 'certificates.tsv')
    check([int(x['n']) for x in sizes] == list(range(48, 75)), 'incomplete manifest')
    for row in sizes:
        n = int(row['n'])
        t, expected, tables = read(n)
        with (folder / f'{n}.bin').open('rb') as f:
            result = subprocess.run([BIN/'intervals', str(n), str(t)], stdin=f,
                                    text=True, capture_output=True, check=True)
        check(result.stdout == expected, 'different exceptions at', n)
        fields = [n, int(row['nodes']), int(row['witnesses']), len(tables)]
        check(list(map(int, result.stderr.split())) == fields, n, 'partition counts')
        print(f'{n}  {2**(n-2) - len(tables)} strictly excluded, '
              f'{len(tables)} exceptions at {t}', flush=True)


def potentials():
    for weighted, counts in [(False, (21347044, 1814707)), (True, (142451, 9619))]:
        env = os.environ.copy()
        env.pop('PRICES', None)
        env.setdefault('OMP_NUM_THREADS', '4')
        env['OMP_WAIT_POLICY'] = 'PASSIVE'
        if weighted:
            env['PRICES'] = str(DATA / 'prices' / '54-21')
        cmd = [BIN / 'bounded', '0', '54', '21', '11', '9', '4', '1']
        p = subprocess.run(cmd, check=True, input="493 -\n", text=True,
                           capture_output=True, env=env)
        check(p.stdout.strip() == '493 1,4,9,11,21', 'disagreement at 54')
        check('usable rows 19293552 initial upper 520 ' in p.stderr, 'projection counts')
        match = re.search(r'^rank 1 .* total (\d+) tests \d+ peak (\d+) ', p.stderr, re.M)
        check(match and tuple(map(int, match.groups())) == counts, 'reverse counts')
        kind = 'Both bounds' if weighted else 'First bound'
        print(f'{kind}  maximum 493, expanded {counts[0]}, peak {counts[1]}', flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--intervals', type=Path, metavar='CERT', help='directory with all raw streams')
    p.add_argument('--potentials', action='store_true', help='two evaluations of table B at 54')
    a = p.parse_args()
    if not a.intervals and not a.potentials:
        p.error('select --intervals or --potentials')
    if a.potentials:
        potentials()
    if a.intervals:
        interval_replay(a.intervals)


if __name__ == '__main__':
    main()
