"""Check connected dual sides, weight balance, and separator length."""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from random import Random
from subprocess import run

from planar import cycle, instance

HERE = Path(__file__).resolve().parent.parent
LEAN = HERE.parent / 'lean'


def tube(width, depth):
    ring = list(range(width))
    faces = [(b, a, width * depth) for a, b in cycle(ring)]
    for _ in range(1, depth):
        for a, b in cycle(ring):
            faces.extend(((a, b, a + width), (b, b + width, a + width)))
        ring = [i + width for i in ring]
    faces.extend((a, b, width * depth + 1) for a, b in cycle(ring))
    return faces


def case(rng, num):
    if num < 4:
        size = (33, 48, 80, 120)[num]
        faces = tube(3 + num % 2, size)
    elif num % 4 == 0:
        faces = tube(rng.randint(3, 10), rng.randint(1, 14))
    else:
        _, _, _, a, b, *_ = instance(rng, rng.randint(3, 24), rng.randint(1, 22),
                                     rng.randint(1, 12), 'unit')
        faces = a + b
    rng.shuffle(faces)
    index = {d: i for i, f in enumerate(faces) for d in cycle(f)}
    assert len(index) == 3 * len(faces)
    n = len({x for f in faces for x in f})
    assert n + len(faces) == 2 + len(index) // 2
    rot = {d[::-1]: nxt for f in faces for d, nxt in cycle(list(cycle(f)))}
    darts = list(index)
    rng.shuffle(darts)
    key = {d: i for i, d in enumerate(darts)}
    if num % 3 == 0:
        w = [1] * len(faces)
    elif num % 3 == 1:
        w = [1] * 4 + [0] * (len(faces) - 4)
        rng.shuffle(w)
    else:
        w = [rng.randint(0, 4) for _ in faces]
        if 4 * max(w) > sum(w) or sum(w) == 0:
            w = [1] * len(faces)
    s = rng.randrange(len(index))
    rows = [n, len(darts), len(faces), s]
    for d in darts:
        rows.extend((d[0], key[d[::-1]], key[rot[d]], index[d]))
    rows.extend(w)
    return ' '.join(map(str, rows)), (w, index, faces)


def verify(line, w, index, faces):
    assert len(line) == len(faces) and set(line) == {'a', 'b'}, line[:80]
    for char in ('a', 'b'):
        inside = {i for i, bit in enumerate(line) if bit == char}
        assert 12 * sum(w[i] for i in inside) >= sum(w)
        stack = [next(iter(inside))]
        seen = set(stack)
        while stack:
            for d in cycle(faces[stack.pop()]):
                j = index[d[::-1]]
                if j in inside and j not in seen:
                    seen.add(j)
                    stack.append(j)
        assert seen == inside
    cut = [d for d in index if line[index[d]] != line[index[d[::-1]]]]
    side = 2 ** ((len(index).bit_length() + 1) // 2)
    assert len(cut) <= 10 * side + 2
    assert set(Counter(d[0] for d in cut).values()) == {2}
    return len(cut) // 2


def main():
    p = ArgumentParser()
    p.add_argument('--cases', type=int, default=60)
    p.add_argument('--seed', type=int, default=3774096)
    args = p.parse_args()
    rng = Random(args.seed)
    items = [case(rng, i) for i in range(args.cases)]
    proc = run(['lake', 'env', 'lean', '--run', '../verification/separator.lean'],
               cwd=LEAN, text=True, input='\n'.join(x for x, _ in items) + '\n',
               capture_output=True)
    if proc.returncode:
        raise RuntimeError(proc.stderr + proc.stdout[-1000:])
    output = proc.stdout.splitlines()
    assert len(output) == len(items)
    sizes = [verify(line, *data) for line, (_, data) in zip(output, items)]
    print('lean_separator.py passed', len(items), 'weighted spheres',
          sum(len(x[1][0]) for x in items), 'faces', max(sizes), 'maximum cycle length')


if __name__ == '__main__':
    main()
