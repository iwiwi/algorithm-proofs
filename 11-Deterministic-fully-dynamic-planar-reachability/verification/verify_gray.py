"""Audit the summary of test_poll.py --gray4 by explicit closure.

This reads no answers from the Lean driver. It checks the state counts
and summary totals, supplementing the driver's answer-by-answer BFS test.
"""
import argparse
import json
from pathlib import Path


def totals():
    n = 4
    graphs = []
    for code in range(1 << 12):
        adj = [1 << i for i in range(n)]
        for i in range(n):
            for j in range(n):
                if i != j and code & (1 << (3*i + j - int(j > i))):
                    adj[i] |= 1 << j
        for via in range(n):
            for i in range(n):
                if adj[i] & (1 << via):
                    adj[i] |= adj[via]
        strong = {tuple(j for j in range(n)
                        if adj[i] & (1 << j) and adj[j] & (1 << i))
                  for i in range(n)}
        graphs.append((sum(row.bit_count() for row in adj), len(strong)))

    edits = len(graphs) - 1
    yes = sum(t for t, _ in graphs)
    answers = len(graphs) * n * n
    merges = splits = 0
    prev, last = n, 0
    seen = set()
    for j in range(len(graphs)):
        code = j ^ (j // 2)
        if code in seen or (j and (code ^ last).bit_count() != 1):
            raise ValueError("Invalid Gray order")
        seen.add(code)
        _, k = graphs[code]
        merges += k < prev
        splits += k > prev
        prev, last = k, code
    return {"true": yes, "false": answers - yes, "queries": answers, "edits": edits,
            "resets": edits // 8, "merges": merges, "splits": splits,
            "instances": (edits + 63) // 64}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("summary", type=Path, nargs="?",
                    help="output of test_poll.py --gray4, one line per batch")
    args = ap.parse_args()
    expected = totals()
    print("Warshall expectations", json.dumps(expected, sort_keys=True))
    if not args.summary:
        return
    lines = args.summary.read_text().splitlines()
    batches = []
    for start in range(0, expected["edits"], 64):
        size = min(expected["edits"] - start, 64)
        replies = 16 * (size + int(start == 0))
        batches.append(f"gray-4-{start:04} ok {size} edits {replies} queries")
    if lines[:-1] != batches + ["fully observed states 4 4096"]:
        raise ValueError("Missing or inconsistent batch counts")
    if json.loads(lines[-1]) != expected:
        raise ValueError("Totals disagree")
    print("All batches and all eight counts match.")


if __name__ == "__main__":
    main()
