#!/usr/bin/env python3
"""Recreate and compare both printed result tables. No binaries required."""
import argparse
from decimal import Decimal
from pathlib import Path
import replay

ROOT = Path(__file__).resolve().parents[1]
CORES = {(26, 9, 7, 4, 1): 'A', (21, 11, 9, 4, 1): 'B',
         (32, 11, 9, 4, 1): 'C', (30, 11, 9, 4, 1): 'D'}


def short(table):
    head, core = table[:-5], table[-5:]
    label = CORES[core]
    if len(head) <= 1:
        return ''.join(map(str, head)) + label
    return '(' + ','.join(map(str, head)) + ',' + label + ')'


def generate():
    checks = replay.rows(ROOT / 'data/certificates.tsv')
    sizes = list(range(48, 75))
    replay.check([int(r['n']) for r in checks] == sizes, 'certificate list')
    replay.check(len(replay.rows(ROOT / 'data/optima.tsv')) == 53, 'TSV length')
    md = ['| Keys | Minimum worst case | All minimizing reduced tables |',
          '|---:|---:|---|']
    tex = []
    total = [0] * 6
    for n, info in zip(sizes, checks):
        t, _, tables = replay.read(n)
        seq = sorted(tables, key=lambda s: (CORES[s[-5:]], s[:-5]))
        s = ', '.join(map(short, seq))
        md.append(f'| {n} | {t} | {s} |')
        rows = int(info['witnesses'])
        masks = sum(k for k, _ in tables.values())
        tex.append(fr'{n} & {t} & ' + '$' + s + fr'$ & {rows:,} & {masks:,} \\')
        if n in (52, 57, 62, 67):
            tex.append(r'\addlinespace[2pt]')
        amounts = [1 << (n-2), len(seq), int(info['nodes']), rows, masks, int(info['bytes'])]
        total = [x+y for x, y in zip(total, amounts)]
    replay.check(total == [9444732895370546249728, 53, 142680752, 242441632,
                           3769887256, 16513898138], 'aggregates', total)
    tex.append(r'\bottomrule')
    return '\n'.join(md), '\n'.join(tex) + '\n'


def check71():
    path = ROOT / 'data/examples71.txt'
    extra = set()
    for line in path.read_text().splitlines():
        label, gaps, *items = line.split()
        hs = tuple(reversed(tuple(map(int, gaps.split(',')))))
        replay.check(label == '735' and hs[1:] == (32, 11, 9, 4, 1), '71 label')
        replay.check(replay.cost(71, hs, list(map(int, items))) == 735, '71 example')
        extra.add(hs[0])
    replay.check(extra == {67, 69, 70}, '71 gaps')


def check_ledger(paper):
    guide = (ROOT/'verification/README.md').read_text()
    ledger = replay.rows(ROOT/'data/replay.tsv')
    replay.check([int(r['n']) for r in ledger] == list(range(48, 75)), 'ledger length')
    for r in ledger:
        n = int(r['n'])
        t, _, tables = replay.read(n)
        masks = sum(x for x, _ in tables.values())
        peak = max(x for _, x in tables.values())
        total = 2**(n-2)
        fields = 'optimum ties reduced excluded cutoff expanded largest_layer'.split()
        replay.check([int(r[k]) for k in fields] ==
                     [t, len(tables), total, total-len(tables), t+1, masks, peak],
                     'ledger counts', n)
        for gaps in tables:
            if gaps[-5] == 26:
                prefix = f'| {n} | {short(gaps)} | '
                replay.check(any(line.startswith(prefix) and line.endswith(f' | {t} |')
                                 for line in guide.splitlines()), 'direct check row', n)
    replay.check(sum(int(r['forward_cells']) for r in ledger) == 8254989078, 'cells')
    for key in ('lower', 'cpu', 'cuda', 'compare'):
        elapsed = sum(Decimal(r[key+'_s']) for r in ledger)
        peak = max(int(r[key+'_kib']) for r in ledger)
        replay.check(f'| {elapsed:,.2f} | {peak:,} |' in guide, 'resource row', key)
        if key != 'compare':
            replay.check(f'& {elapsed:,.2f} & {peak:,}' in paper, 'paper resources', key)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--show', choices=['tex', 'markdown'], help='print instead of comparing')
    a = p.parse_args()
    md, tex = generate()
    check71()
    if a.show:
        print(tex if a.show == 'tex' else md + '\n', end='')
        return
    readme = (ROOT / 'README.md').read_text()
    paper = (ROOT / 'paper/main.tex').read_text()
    replay.check((ROOT / 'paper/rows.tex').read_text() == tex, 'paper rows')
    replay.check(readme.count('\n' + md + '\n\n') == 1, 'README rows')
    replay.check(paper.count(r'\input{rows.tex}') == 1, 'table inclusion')
    check_ledger(paper)
    for core, label in CORES.items():
        entry = label + '=(' + ','.join(map(str, core)) + ')'
        replay.check(entry in paper and entry in readme, 'core', label)
    print('Both tables agree with all 27 sizes and 53 optima. All 56 input costs agree.')


if __name__ == '__main__':
    main()
