"""Test the syntax of the Lean program by a separate interpreter in C++."""

import argparse
from itertools import chain, permutations
from random import Random
from subprocess import PIPE, Popen

from check import adversarial, all_rectangles, examples
from oracle import answer, check_reports
from slabs import sweep


def parts(values, n):
    if not n:
        yield []
        return
    for i in range(0, len(values), n):
        yield values[i:i+n]


def run(vm, p, queries, report=False, slabs=False, chunk=False):
    if slabs:
        return sweep(p, queries, lambda part: run(vm, p, part, chunk=True))
    line = chain((len(p), len(queries)), p, chain.from_iterable(queries))
    vm.stdin.write(" ".join(map(str, line)) + "\n")
    vm.stdin.flush()
    data = list(map(int, vm.stdout.readline().split()))
    n = 5 + (len(queries) or int(chunk))
    if len(data) < n or (not report and len(data) != n):
        raise RuntimeError("missing interpreter output")
    work, cells, entries, hits, depth = data[:5]
    if entries + hits > work or depth > work or cells > work + 20*(len(p)+1):
        raise AssertionError("interpreter accounting failure")
    if chunk:
        return work, data[5:n]
    empty = 0
    for q, actual in zip(queries, data[5:n]):
        expected = answer(p, q)
        if actual != expected:
            raise AssertionError((p, q, expected, actual))
        empty += expected == 0
    if report:
        check_reports(p, queries, data[5:n], data[n:])
    return work, empty


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("interpreter")
    ap.add_argument("syntax")
    ap.add_argument("--through", type=int, default=5)
    ap.add_argument("--stress", action="store_true")
    ap.add_argument("--stress-through", type=int, default=257,
                    help="Largest generated stress size, used together with --stress")
    ap.add_argument("--static", action="store_true")
    ap.add_argument("--report", action="store_true", help="Also verify every emitted chain")
    ap.add_argument("--slabs", action="store_true", help="Use the offline slab controller")
    args = ap.parse_args()
    if args.slabs and (args.static or args.report):
        ap.error("--slabs requires a batch program")
    if args.report:
        args.static = True
    rounds = total = executed = work = empty = 0
    rng = Random(20261222)
    cmd = [args.interpreter, args.syntax]
    if args.report:
        cmd.append("--report")
    elif args.slabs:
        cmd.append("--slabs")
    elif args.static:
        cmd.append("--static")

    def groups(values, n):
        # One immutably prepared state can serve an arbitrary number of requests.
        return [values] if args.static else parts(values, n)

    with Popen(cmd, text=True, stdin=PIPE, stdout=PIPE) as vm:
        try:
            for n in range(args.through+1):
                cases = all_rectangles(n)
                for p in permutations(range(1, n+1)):
                    for queries in groups(cases, n):
                        w, z = run(vm, p, queries, args.report, args.slabs)
                        rounds += 1
                        executed += len(queries)
                        work += w
                        empty += z
                    total += len(cases)
                assert executed == total
                print("Through", n, "rectangles", total, "empty", empty, "batches", rounds, "steps", work, flush=True)
            if args.stress:
                for n in (16, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257):
                    if n > args.stress_through:
                        break
                    for p in adversarial(n, rng):
                        for qs in groups(examples(n, rng), n):
                            w, z = run(vm, p, qs, args.report, args.slabs)
                            rounds += 1
                            executed += len(qs)
                            work += w
                            empty += z
                    print("Stress size", n, "complete", flush=True)
        finally:
            vm.stdin.close()
        if vm.wait():
            raise RuntimeError("interpreter failed")
    print("Passed", rounds, "batches,", executed, "answers,", empty, "empty,", work, "steps")


if __name__ == "__main__":
    main()
