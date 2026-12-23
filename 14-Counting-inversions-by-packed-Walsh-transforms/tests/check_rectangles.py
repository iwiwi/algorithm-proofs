"""Test the four-corner reduction and the program surrounding the two jobs."""
from itertools import combinations_with_replacement, product
from random import Random
import sys

from check_fast import Parser, require
from check_vector import brute
from check_words import Words


def direct(points, boxes):
    return [sum(a <= x <= b and c <= y <= d for x, y in points)
            for (a, c), (b, d) in boxes]


def corner(points, boxes, sx, sy):
    r = len(points)
    n = r + len(boxes)
    events = list(points) + [(q[1-sx][0], q[1-sy][1]) for q in boxes]
    order = sorted(range(n), key=lambda i: (events[i][0], -i if sx else i))
    other = sorted(range(n), key=lambda i: (events[i][1], -i if sy else i))
    height = [0]*n
    for j, i in enumerate(other):
        height[i] = n-j
    all_counts = brute([height[i] for i in order])
    blue_counts = brute([height[i] if i >= r else 0 for i in order])
    out = [0]*len(boxes)
    for j, i in enumerate(order):
        if i >= r:
            require(all_counts[j] >= blue_counts[j])
            out[i-r] = all_counts[j] - blue_counts[j]
    return out


def check(points, boxes):
    answers = [corner(points, boxes, sx, sy) for sx, sy in
               [(False, False), (True, True), (True, False), (False, True)]]
    for (uu, ll, lu, ul), z in zip(zip(*answers), direct(points, boxes), strict=True):
        require(uu+ll >= lu and uu+ll-lu >= ul and uu+ll-lu-ul == z)


class Plane(Words):
    def __init__(self, points, boxes, program):
        n = len(points)+len(boxes)
        k = max(1, n.bit_length())
        self.width = 128*(k+1)
        self.cells = 256*(n+1)
        self.mem = [{} for _ in range(32)]
        self.r = [n]+[0]*599
        off = 128*(n+1)
        self.write(4, off, len(points))
        for b in range(4):
            data = [p[b//2] for p in points] + [q[b%2][b//2] for q in boxes]
            for j, x in enumerate(data):
                require(0 <= x < 1 << (16*(k+1)))
                self.write(b, off+j, x)
        old = [dict(row) for row in self.mem[:5]]
        self.jobs = 0
        program(self)
        require(self.jobs == 16)
        for b, row in enumerate(old):
            require(all(self.read(b, i) == x for i, x in row.items()))
        for j, z in enumerate(direct(points, boxes)):
            require(self.read(5, j) == z)
            for b, (sx, sy) in enumerate([(0, 0), (1, 1), (1, 0), (0, 1)], 10):
                q = boxes[j]
                count = sum(x+sx <= q[1-sx][0] and y+sy <= q[1-sy][1] for x, y in points)
                require(self.read(b, off+len(points)+j) == count)

    def job(self, code):
        # Check the source job under its own narrower bounds. The wrapper
        # sees the same answers as after the two arithmetic translations.
        n = self.r[0]
        k = max(1, n.bit_length())
        old_width, old_cells = self.width, self.cells
        self.width, self.cells = 16*(k+1), 16 << k
        self.jobs += 1
        require(all(not x for b, row in enumerate(self.mem)
                    for i, x in row.items() if i < 128*(n+1) and not (b == 0 and i < n)))
        t = code(self)
        self.width, self.cells = old_width, old_cells
        return t


def main():
    with open(sys.argv[1], encoding="ascii") as f:
        rank = Parser(next(f))
        schedule = next(f)
        require(next(f, None) is None and rank.name == "rankJob")
    with open(sys.argv[2], encoding="ascii") as f:
        next(f)
        vec = Parser(next(f))
        require(vec.name == "entries")
    program = Parser(schedule, {"rankJob": lambda m: m.job(rank.run),
                                "vectorJob": lambda m: m.job(vec.run)})
    require(program.name == "geometry")
    grid = list(product(range(3), repeat=2))
    boxes = [(p, q) for p in grid for q in grid if p[0] <= q[0] and p[1] <= q[1]]
    checks = 0
    for r in range(6):
        for points in combinations_with_replacement(grid, r):
            check(points, boxes)
            checks += len(boxes)
    rng = Random(208129)
    cases = [([], []), (grid, []), ([], boxes[:3]), (grid[::-1], boxes[::-1]),
             ([(0, 0)]*3, [((0, 0), (0, 0))]*3)]
    for r, q in [(1, 1), (1, 2), (3, 1), (2, 5), (3, 5), (6, 3), (9, 7), (6, 11)]:
        w = 16*((r+q).bit_length()+1)
        high = (1 << w)-1
        values = [0, 1, high//2, high//2+1, high-1, high]
        points = [(rng.choice(values), rng.choice(values)) for _ in range(r-1)]
        points.append((high, high))
        intervals = list(combinations_with_replacement(values, 2))
        queries = [((high, high), (high, high))]
        for _ in range(q-1):
            (a, b), (c, d) = rng.choices(intervals, k=2)
            queries.append(((a, c), (b, d)))
        cases.append((points, queries))
    for ps, qs in cases:
        check(ps, qs)
        Plane(ps, qs, program.run)
    print(f"Checked {checks} grid rectangles and {len(cases)} program runs with ordinary jobs.")


if __name__ == "__main__":
    main()
