"""Regression for the Lean finite-array strict LIS controller.

Decode raw blocks independently of the answer, reconstruct both partitions,
and use oracle.quadratic on the entire edited list. No patience tails are used.
"""
import argparse
from itertools import permutations, product
from json import loads
from math import isqrt
from random import Random
from subprocess import run

from oracle import quadratic, update

OPCODE = {"i": 1, "d": 2, "s": 3}


def exhaustive(maxlen):
    keys = (-1, 0, 1)
    yield 0, (), []
    for m in range(maxlen+1):
        for word in product(keys, repeat=m):
            moves = []
            for i in range(m+1):
                for key in keys:
                    moves += [("i", i, key), ("d", i)]
                if i < m:
                    moves += [("d", i), ("i", i, word[i])]
                    for key in keys:
                        moves += [("s", i, key), ("s", i, word[i])]
            yield m+1, word, moves
    for word in permutations(range(maxlen+1)):
        m = len(word)
        yield m+1, word, [("i", m, 0), ("s", m//2, 0), ("d", 0),
                          ("d", m-1), ("i", 0, -1)]


def adaptive(cap, initial, length, seed):
    """Adversary uses past quadratic answers, length and the rebuild age."""
    rng = Random(seed)
    seq = list(initial)
    b = isqrt(cap-1)+1
    ans = quadratic(seq)
    for i in range(length):
        m = len(seq)
        actions = ("i" if not m else "dssss" if m == cap else "iiiddssss")
        tag = actions[(rng.randrange(len(actions)) + ans) % len(actions)]
        end = m - (tag != "i")
        edge = 2*b*(i%b)
        j = rng.choice([0, end, min(edge, end), min(max(0, edge-1), end),
                        min(b, end), ans % (end+1), rng.randrange(end+1)])
        v = rng.choice([-(1 << 90),-1,0,0,1,ans,m-ans,1 << 112,rng.randrange(-cap,cap+1)])
        op = (tag,j) if tag == "d" else (tag,j,v)
        ans = update(seq, op)
        yield op


def stress(maxcap, rounds):
    for n in (1,2,3,4,5,8,9,10,15,16,17,25,26,36,49):
        if n > maxcap:
            break
        for w in ([], list(range(n)), list(reversed(range(n))), [3]*n):
            yield n, w, list(adaptive(n, w, rounds, n*1523+len(w)))
        moves = [("i", 0, n-i) for i in range(n)]
        moves += [("s", j, j%2) for j in reversed(range(n))]
        moves += [("s", j, 11*j) for j in range(n)]
        moves += [("d", (n-j-1 if j%2 else 0)) for j in range(n)]
        yield n, [], moves
        w = [2*i+1 for i in range(n-1)]
        yield n, w, [op for i in range(n) for op in (("i",i,2*i),("d",i))]


def patch(slots, op):
    """Independent rank locator on raw sublists. The left slot owns an
    insertion on a cut. Deletion skips empty blocks."""
    tag, rank, *args = op
    if tag == "s":
        patch(slots, ("d", rank))
        patch(slots, ("i", rank, args[0]))
        return
    for block in slots:
        if rank + int(tag == "d") <= len(block):
            if tag == "d":
                del block[rank]
            else:
                block.insert(rank, args[0])
            return
        rank -= len(block)
    raise AssertionError("no block for edit")


def encode_case(cap, word, moves, initial_slots):
    lines = [" ".join(map(str, (0,cap,initial_slots,*word)))]
    lines += [" ".join(map(str, (OPCODE[tag],*arg))) for tag,*arg in moves]
    return lines


def batch(program, cases, reservations):
    encoded = [encode_case(*case, slots) for case,slots in zip(cases,reservations,strict=True)]
    lines = [line for history in encoded for line in history]
    proc = run(program, input="\n".join(lines)+"\n", text=True, stdout=-1, check=True)
    outputs = proc.stdout.splitlines()
    assert len(outputs) == len(lines), (len(outputs),len(lines))
    start = 0
    results = []
    for case, slots, history in zip(cases,reservations,encoded,strict=True):
        end = start+len(history)
        results.append(trial(*case, slots, history, outputs[start:end]))
        start = end
    return results


def trial(cap, word, moves, initial_slots, lines, outs):
    b = 1 if cap == 0 else isqrt(cap-1)+1
    L = (16*(b+1)**2+1).bit_length()
    prep = 126+(3500+29477*L+136340*L*L)*b+(3394+29477*L+136340*L*L)*b*b
    cost = 32860+309309*L+1335492*L*L+(68756+828400*L+4240984*L*L)*b
    arena = 80000000000*(cap+1).bit_length()**2*(cap+1)
    seq = list(word)
    full = [seq[j*b:(j+1)*b] for j in range(b)]
    prefix = []
    switched = total = high = largest = 0
    answers = []
    for i,out in enumerate(outs):
        head,usage,old,new = out.split("|")
        rep,ticks,actual_b,age = map(int,head.split())
        live,shadow = loads(old),loads(new)
        used,copy,allocated,other = loads(usage)
        if i:
            op = moves[i-1]
            expected = update(seq, op)
            patch(full, op)
            if op[1] < sum(map(len,prefix)):
                patch(prefix, op)
            j = sum(map(len,prefix))
            prefix.append(seq[j:j+2*b])
            if len(prefix)==b:
                full,prefix = prefix,[]
                switched += 1
            assert 0 < ticks <= cost
            largest = max(largest,ticks)
        else:
            expected = quadratic(seq)
            assert 0 < ticks <= prep
        context = (i,lines[i],cap,seq,out)
        assert rep == expected, context
        assert actual_b == b and age == i%b and len(seq)<=cap, context
        assert full == live and prefix == shadow and sum(live,[]) == seq, context
        p = sum(shadow,[])
        assert p == seq[:len(p)] and len(seq)-len(p) <= (b-age)*b, context
        assert all(len(slot)<=3*b+age for slot in live), context
        assert all(len(slot)<=2*b+age for slot in shadow), context
        assert 0 <= used <= allocated <= arena and 0 <= copy <= other <= arena, context
        assert copy <= age*cost and used <= prep+(b+age)*cost, context
        if initial_slots:
            assert allocated == other == initial_slots, context
        if not age:
            assert copy == 0 and shadow == [], context
        answers.append((rep,ticks,age,used,copy))
        total += ticks
        high = max(high,allocated,other)
    return switched,total,high,largest,answers


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--maxlen",type=int,default=3)
    p.add_argument("--maxcap",type=int,default=17)
    p.add_argument("--rounds",type=int,default=36)
    p.add_argument("--binary",default="lean/.lake/build/bin/RamDriver")
    p.add_argument("--replay",action="store_true",help="repeat using fixed measured high-water sizes")
    p.add_argument("--tree",action="store_true",help="execute the tree representation of the controller")
    p.add_argument("--compare",action="store_true",help="also compare numeric and tree instruction traces")
    args = p.parse_args()
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    program = [args.binary] + (["--tree"] if args.tree else [])
    cases = [*exhaustive(args.maxlen),*stress(args.maxcap,args.rounds)]
    edits = total = switched = largest = high = fixed = 0
    results = batch(program, cases, [0]*len(cases))
    if args.replay:
        repeat = batch(program, cases, [record[2] for record in results])
        assert repeat == results
    if args.compare:
        other = [args.binary] + ([] if args.tree else ["--tree"])
        assert batch(other, cases, [0]*len(cases)) == results
    for (_,_,moves),(count,ticks,slots,peak,trace) in zip(cases,results,strict=True):
        if args.replay:
            fixed += len(trace)
        edits += len(moves)
        switched += count
        total += ticks
        largest = max(largest,peak)
        high = max(high,slots)
    print(f"PASS {len(cases)} histories, {edits} edits, {edits+len(cases)} states, {switched} promotions")
    print(f"PASS {total} controller transitions, {largest} peak ticks/edit, {high} peak pairs/bank")
    print("Checked quadratic strict LIS, decoded live and shadow blocks, ages, sizes, allocations and timing bounds")
    print("Controller", "tree" if args.tree else "numeric instruction addresses")
    if args.compare:
        print("PASS numeric and tree run times, decoded states, answers and allocations agree")
    if args.replay:
        print(f"PASS {fixed} fixed-size replay states with identical answers, timings and active allocations")


if __name__ == "__main__":
    main()
