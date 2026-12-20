#!/usr/bin/env python3
"""Replay the detached archives without storing any raw certificates."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import subprocess
from tempfile import TemporaryFile
from replay import BIN, DATA, check, read, rows


def verify(path, compressed_hash, item):
    n = int(item['n'])
    t, exceptions, winners = read(n)
    cmd = [BIN/'check', str(n), str(t+1), item['split']]
    with path.open('rb') as src:
        compressed = sha256()
        for block in iter(lambda: src.read(2**22), b''):
            compressed.update(block)
        check(compressed.hexdigest() == compressed_hash, 'compressed digest', n)
        src.seek(0)

        # Only the short exception reports go to temporary files. Pipe the raw
        # bytes through Python so that both the hash and checker see every byte.
        raw = sha256()
        length = 0
        with TemporaryFile(dir=BIN) as out, TemporaryFile(dir=BIN) as err:
            with subprocess.Popen(['zstd', '-qdc'], stdin=src, stdout=subprocess.PIPE) as dec:
                with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=out, stderr=err) as proc:
                    for chunk in iter(lambda: dec.stdout.read(2**20), b''):
                        length += len(chunk)
                        check(length <= int(item['bytes']), 'overlong stream', n)
                        raw.update(chunk)
                        check(proc.stdin.write(chunk) == len(chunk), 'short write', n)
            check(dec.returncode == proc.returncode == 0, 'decompression or checker failed', n)
            check(length == int(item['bytes']) and raw.hexdigest() == item['sha256'],
                  'raw length or digest', n)
            out.seek(0)
            err.seek(0)
            check(out.read() == exceptions.encode(), 'exception list', n)
            expected = (f"n {n} threshold {t+1} tables {2**(n-2)} nodes {item['nodes']} "
                        f"witnesses {item['witnesses']} exceptions {len(winners)}\n")
            check(err.read() == expected.encode(), 'coverage', n)
    print(f'{n}  {2**(n-2)} covered, {2**(n-2)-len(winners)} excluded at {t+1}, '
          f'{len(winners)} at {t}', flush=True)
    return len(winners)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('bundle', type=Path, help='directory of detached .bin.zst files')
    p.add_argument('sizes', type=int, nargs='*', help='default 48 through 74')
    args = p.parse_args()
    hashes = {}
    for line in (DATA/'zstd.sha256').read_text().splitlines():
        value, name = line.split()
        check(name not in hashes, 'duplicate compressed file')
        hashes[name] = value
    manifest = rows(DATA/'certificates.tsv')
    check([int(row['n']) for row in manifest] == list(range(48, 75)), 'raw manifest')
    check(set(hashes) == {f'{n}.bin.zst' for n in range(48, 75)}, 'compressed manifest')
    sizes = args.sizes or list(range(48, 75))
    check(len(sizes) == len(set(sizes)) and set(sizes) <= set(range(48, 75)), 'sizes')
    total = 0
    for n in sizes:
        name = f'{n}.bin.zst'
        total += verify(args.bundle/name, hashes[name], manifest[n-48])
    print(f'{len(sizes)} sizes, {total} attaining inputs and all exclusions checked.')


if __name__ == '__main__':
    main()
