"""Small differential checks of the word instructions, including both external interfaces."""

import argparse
from itertools import chain, permutations
from subprocess import PIPE, Popen

from oracle import answer, check_reports
from slabs import sweep


def rectangles(n):
    sides = [(i, j) for i in range(1, n+1) for j in range(i, n+1)]
    return [a+b for a in sides for b in sides]


def run(vm, word, boxes, static, mass, offset, slope, wide, star, capped, report=False, slabs=False, chunk=False):
    if slabs:
        return sweep(word, boxes, lambda part: run(vm, word, part, False, mass, offset, slope,
                                                  False, False, False, chunk=True))
    values = chain([len(word), len(boxes)], word, chain.from_iterable(boxes))
    print(*values, file=vm.stdin, flush=True)
    reply = list(map(int, vm.stdout.readline().split()))
    n = (len(boxes) or int(chunk)) + 7
    if len(reply) < n or (not report and len(reply) != n):
        raise RuntimeError("incomplete word interpreter response")
    steps, setup, longest, peak, charge, base, rounds = reply[:7]
    if not (0 < peak <= steps and 0 < setup <= steps and setup+longest <= steps):
        raise AssertionError("invalid step count")
    if not static and setup != steps:
        raise AssertionError("batch accounting failure")
    h = (len(word)+1).bit_length()
    j = ((h+1).bit_length()+1).bit_length()
    if star:
        x, count = h, 0
        while x >= 4:
            x, count = (x+1).bit_length(), count+1
        j = min(j, max(4, (count+1).bit_length()//5))
    if capped:
        j = min(j, 2**14)
    width = 2 * (offset + slope*h + 4)
    e = h//j//2+1 if wide else 1
    if (base, rounds) != (2**e, 2*((width-1)//e+1)):
        raise AssertionError("wrong dictionary settings")
    if charge != mass + (32+base) * (len(word)+1+setup+longest):
        raise AssertionError("word charge mismatch")
    if chunk:
        return steps, reply[7:n]
    expected = [answer(word, q) for q in boxes]
    if expected != reply[7:n]:
        raise AssertionError((word, boxes, reply[7:n], expected))
    if report:
        check_reports(word, boxes, expected, reply[n:])
    return steps, expected.count(0)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("interpreter")
    parser.add_argument("program")
    parser.add_argument("--digits", action="store_true", help="Use the specialized radix loops")
    parser.add_argument("--through", type=int, default=2)
    parser.add_argument("--wide", action="store_true", help="Check the wide dictionary setting")
    parser.add_argument("--star", action="store_true", help="Check the iterated schedule")
    parser.add_argument("--packet", action="store_true", help="Check the packet search schedule")
    parser.add_argument("--capped", action="store_true", help="Check the fixed power d = 4")
    parser.add_argument("--radix-case", action="store_true",
                        help="Also exercise four-way addressing at size 31, for a wide static program")
    parser.add_argument("--report", action="store_true", help="Also verify every emitted chain")
    parser.add_argument("--slabs", action="store_true", help="Use the offline slab controller")
    args = parser.parse_args()
    if args.report:
        args.packet = True
    if args.capped and not args.packet:
        parser.error("--capped requires --packet")
    star = args.star
    wide = args.wide or star or args.packet
    with open(args.program, encoding="ascii") as program:
        offset, slope, mass, p, q, rows = map(int, program.readline().split())
    if slope != (104 if args.packet else 2):
        raise AssertionError("wrong word-width rule")
    static = p != q
    print("Static" if static else "Batch", "offset", offset, "slope", slope, "mass", mass, "rows", rows, flush=True)
    runs = cases = steps = empty = 0
    cmd = [args.interpreter, args.program]
    if args.report:
        cmd.append("--report")
    if args.slabs:
        if static or wide:
            parser.error("--slabs requires a batch program")
        cmd.append("--slabs")
    if args.digits:
        cmd.append("--digits")
    with Popen(cmd, text=True, stdin=PIPE, stdout=PIPE) as vm:
        try:
            for n in range(args.through + 1):
                boxes = rectangles(n)
                for word in permutations(range(1, n+1)):
                    groups = ([boxes] if static or not n else
                              (boxes[i:i+n] for i in range(0, len(boxes), n)))
                    for group in groups:
                        used, zeros = run(vm, word, group, static, mass, offset, slope, wide, star, args.capped, args.report, args.slabs)
                        steps += used
                        cases += len(group)
                        empty += zeros
                        runs += 1
                print("Through", n, "runs", runs, "rectangles", cases,
                      "empty", empty, "transitions", steps, flush=True)
            if args.radix_case:
                if not (static and wide):
                    raise ValueError("--radix-case requires a wide static program")
                word = list(range(31, 0, -1))
                boxes = [(1,31,1,31), (2,30,3,27), (1,1,31,31), (1,1,1,1),
                         (31,31,1,1), (2,16,1,4), (11,27,3,5), (1,31,1,31)]
                used, zeros = run(vm, word, boxes, static, mass, offset, slope, wide, star, args.capped, args.report, args.slabs)
                print("Radix 4, size 31, rectangles", len(boxes), "empty", zeros,
                      "transitions", used, flush=True)
        finally:
            vm.stdin.close()
        if vm.wait():
            raise RuntimeError("word interpreter failed")


if __name__ == "__main__":
    main()
