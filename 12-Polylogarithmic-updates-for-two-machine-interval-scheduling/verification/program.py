"""Optional small executions of the four Lean-generated programs."""

from __future__ import annotations

import argparse
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile

from check import exhaustive
from replay import LEAN, ROOT, require

TABLE_HASH = "3bb91826967350adf5132e0302e3be25549e2011c48ac2967e444c3f21a9aca7"

# Each init starts a fresh history. Erasing 3 and adding it again also
# crosses an arena boundary. The larger run includes a non-renewing edit.
TESTS = [
    "init 0",
    "init 1 3 0 3",
    "- 3",
    "+ 3 4 5",
    "init 3 0 0 2 1 0 2 2 0 2",
    "init 4 3 0 3 4 1 4 5 2 5 6 3 5",
    "- 3",
]
INSERT = ["init 2 3 0 3 4 1 4", "+ 5 2 5"]


def verify(requests, rows):
    """Check the simulator output against all depth-feasible subsets."""
    active = {}
    require(len(rows) == len(requests), "Incomplete transcript")
    for command, row in zip(requests, rows):
        action, *values = command.split()
        data = list(map(int, values))
        if action == "init":
            active = {}
            require(len(data) == 1 + 3*data[0], "Malformed input")
            data = data[1:]
        if action == "-":
            del active[data[0]]
        else:
            for h, l, r in zip(data[::3], data[1::3], data[2::3]):
                require(h not in active and l < r, "Illegal input")
                active[h] = l, r
        count, edit, listing, *raw = map(int, row.split())
        require(edit > 0 and listing > 0, "Missing charge")
        require(count == exhaustive(list(active.values())), "Incorrect count")
        selected = dict(zip(raw[::3], zip(raw[1::3], raw[2::3])))
        require(3*count == len(raw) and len(selected) == count, "Invalid output size")
        require(all(active.get(h) == job for h, job in selected.items()), "Foreign job")
        require(exhaustive(list(selected.values())) == count, "Infeasible output")


def emit(table):
    env = dict(os.environ)
    env.setdefault("LEAN_NUM_THREADS", "2")
    subprocess.run(["lake", "build", "emit"], check=True, cwd=LEAN, env=env)
    direct = subprocess.run([LEAN / ".lake/build/bin/emit", "--empty"], check=True,
                            cwd=LEAN, env=env, text=True, stdout=subprocess.PIPE)
    print("Lean on empty input including delivery", direct.stdout.strip(), flush=True)
    with table.open("wb") as output:
        subprocess.run([LEAN / ".lake/build/bin/emit"], check=True, cwd=LEAN,
                       env=env, stdout=output)
    return tuple(map(int, direct.stdout.split()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, help="Use an already emitted table with the same hash")
    choices = parser.add_mutually_exclusive_group()
    choices.add_argument("--long", action="store_true", help="Include deletions, reuse and ties")
    choices.add_argument("--insert", action="store_true", help="Only the slow three-way overlap case")
    args = parser.parse_args()
    requests = INSERT if args.insert else TESTS if args.long else TESTS[:2]
    with tempfile.TemporaryDirectory(prefix="two-vm-", dir=os.environ.get("TMPDIR", ROOT)) as d:
        table = args.table or Path(d) / "program.txt"
        direct = None if args.table else emit(table)
        digest = sha256(table.read_bytes()).hexdigest()
        require(digest == TABLE_HASH, f"Check the generated program table with SHA-256 {digest}")
        executable = Path(d) / "machine"
        subprocess.run([os.environ.get("CXX", "g++"), "-O3", "-std=c++20",
                        "-Wall", "-Wextra", ROOT / "verification/machine.cpp",
                        "-o", executable], check=True)
        print("Running", len(requests), "states. Output includes charges before delivery.", flush=True)
        result = subprocess.run([executable, table], input="\n".join(requests)+"\n",
                                text=True, stdout=subprocess.PIPE, check=True)
        print(result.stdout, end="")
        rows = result.stdout.splitlines()
        verify(requests, rows)
        if direct and requests[0] == "init 0":
            k, cost, extra = map(int, rows[0].split())
            # n = 0 gives 32 units each for input, count and optional list.
            require(direct == (k, cost+64, extra+32), "Disagreement with Lean on empty input")
            print("Simulator charges on empty input agree with the Lean interpreter.")
        print("All counts and lists agree with subset enumeration.")


if __name__ == "__main__":
    main()
