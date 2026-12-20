#!/usr/bin/env python3
"""Create or restore detached certificates with the zstd CLI, checking raw bytes."""
from argparse import ArgumentParser
import csv
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

DATA = Path(__file__).resolve().parents[1] / 'data'


def digest(p):
    h = sha256()
    with p.open('rb') as f:
        for b in iter(lambda: f.read(4194304), b''):
            h.update(b)
    return h.hexdigest()


def validate(p, row):
    if p.stat().st_size != int(row['bytes']) or digest(p) != row['sha256']:
        raise ValueError('incorrect raw certificate ' + p.name)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('command', choices=['pack', 'unpack'])
    ap.add_argument('source', type=Path)
    ap.add_argument('destination', type=Path)
    ap.add_argument('sizes', nargs='*', type=int)
    a = ap.parse_args()
    sizes = set(a.sizes or range(48, 75))
    if not sizes <= set(range(48, 75)):
        ap.error('size outside 48 through 74')
    a.destination.mkdir(exist_ok=True, parents=True)
    with (DATA / 'certificates.tsv').open() as f:
        manifest = list(csv.DictReader(f, delimiter='\t'))
    for row in manifest:
        n = int(row['n'])
        if n not in sizes:
            continue
        sizes.remove(n)
        raw = f'{n}.bin'
        compressed = raw + '.zst'
        pack = a.command == 'pack'
        src = a.source / (raw if pack else compressed)
        dst = a.destination / (compressed if pack else raw)
        if dst.exists():
            raise FileExistsError(dst)
        with TemporaryDirectory(dir=a.destination) as d:
            tmp = Path(d) / dst.name
            if pack:
                validate(src, row)
            flags = ['-5', '--single-thread'] if pack else ['-d']
            subprocess.run(['zstd', '-q', *flags, '-o', str(tmp), '--', str(src)], check=True)
            if not pack:
                validate(tmp, row)
            tmp.rename(dst)
        print(digest(dst) if pack else row['sha256'], dst.name, sep='  ', flush=True)
    if sizes:
        raise ValueError('incomplete manifest')


if __name__ == '__main__':
    main()

