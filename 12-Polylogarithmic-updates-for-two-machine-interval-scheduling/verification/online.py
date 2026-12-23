"""Cross-check the stand-alone sparse example on finite workloads."""

from __future__ import annotations

from importlib import import_module
from pathlib import Path
from random import Random
import sys

from check import check_listing, exhaustive, greedy
from reference import Lift, residual, scalar

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "example"))
circuit = import_module("circuit")
ordered = import_module("ordered")
schedule = import_module("schedule")
labels = import_module("labels")


def dictionaries():
    r = Random(31912)
    root = None
    expected = {}

    def inspect(t):
        if t:
            inspect(t.left)
            inspect(t.right)
            assert abs(ordered.height(t.left) - ordered.height(t.right)) <= 1
            assert t.height == 1 + max(ordered.height(t.left), ordered.height(t.right))
            assert t.size == 1 + ordered.size(t.left) + ordered.size(t.right)

    for i in range(1800):
        k = i if i < 150 else r.randrange(250)
        v = i if i < 150 or r.randrange(3) else None
        before, old = root, ordered.get(root, k)
        root = ordered.put(root, k, v)
        assert ordered.get(before, k) == old
        if v is None:
            expected.pop(k, None)
        else:
            expected[k] = v
        inspect(root)
        assert list(ordered.items(root)) == sorted(expected.items())
    print("AVL iteration, updates, balance and persistence passed")


def grids():
    writes = 0
    for seed in range(70):
        r = Random(seed)
        p, h = r.randint(1, 15), r.randint(0, 7)
        low = r.randrange(h+1)
        index = circuit.Circuit(p, low)
        ref = {}

        def validate(t):
            if t.bit:
                a, b = validate(t.left), validate(t.right)
                if t.bit >= 1 << low:
                    f = b.after(a)
                else:
                    f = Lift(min(a(x), b(x)) for x in range(p))
            else:
                u, v = ref[t.low]
                f = Lift(min(x, v - p*((u-x)//p)) for x in range(p))
            for x in range(p):
                depth = len(index.rows) - 1
                assert circuit.walk(p, t, depth, x) == f(x)
                assert circuit.walk(p, t, depth, x, True) == f.adj(x)
            return f

        for i in range(125):
            slot, u = r.randrange(1 << h), r.randrange(p)
            v = u + r.randint(-p*5, 2)
            if r.randrange(4) == 0:
                u = v = 0
            index.write(slot, u, v)
            ref[slot] = u, v
            validate(index.root)
            writes += 1
    print(f"Every sparse subtree passed forward and inverse tests after {writes} writes")


def unpack(r):
    """Reconstruct ticket order, checking every node of one packed tree."""
    if r.tray:
        assert r.rank == 0 and not r.children and 1 <= len(r.tray) <= 4
        seq = list(r.tray)
    else:
        assert len(r.children) in (2, 3)
        assert all(t.rank+1 == r.rank for t in r.children)
        seq = [entry for child in r.children for entry in unpack(child)]
    assert 2**r.rank <= len(seq) <= 4*3**r.rank
    high = max((e.job[1] for e in seq if e.role == 1), default=None)
    assert (r.peak.job[1] if r.peak is not None else None) == high
    return seq


def join_stress():
    rng = Random(71853)
    entries = [labels.tickets((i, i % 5, 10000+i))[1] for i in range(2049)]
    count = 0
    for mode in range(3):
        nodes = [labels.Rope(0, e, (e,)) for e in entries]
        while len(nodes) > 1:
            i = (0 if mode == 0 else len(nodes)-2 if mode == 1
                 else rng.randrange(len(nodes)-1))
            a, b = nodes[i:i+2]
            root = labels.join(a, b)
            assert max(a.rank, b.rank) <= root.rank <= max(a.rank, b.rank)+1
            if len(nodes) % 37 == 0:
                assert unpack(root) == unpack(a) + unpack(b)
            nodes[i:i+2] = [root]
            count += 1
        assert unpack(nodes[0]) == entries
    print(f"Left, right and mixed 2-3 joins passed for {count} concatenations")


def catalogue(t, h):
    """Scan *every* label and compute the entire tree potential."""
    if t is None:
        return [], 0
    charge = max(0, 4*t.n - 3*labels.capacity(h))
    assert t.n <= labels.capacity(h)
    if h == 0:
        rows = list(enumerate(t.tray, 1))
    else:
        left, a = catalogue(t.left, h-1)
        right, b = catalogue(t.right, h-1)
        shift = labels.span(h-1)
        rows = left + [(shift + z, u) for z, u in right]
        charge += a+b
    assert len(rows) == t.n and t.first is rows[0][1]
    high = max((u.job[1] for _, u in rows if u.role == 1), default=None)
    assert t.rope.rank <= h
    assert (t.rope.peak.job[1] if t.rope.peak is not None else None) == high
    return rows, charge


def labels_test():
    rng = Random(92010)
    base = [(10*i, i % 11, 21-i % 10) for i in range(48)]
    height, p = 16, 1 << 19
    old = labels.build(height, sorted(s for job in base for s in labels.tickets(job)))
    tape = dict(labels.encode(old, height, p, j) for j in base)
    current = {j[0]: j for j in base}
    credit = issued = changes = rebuilds = 0
    for j in range(1100):
        add = j < 96 or (j >= 192 and (len(current) < 3 or rng.randrange(2) == 0))
        if add:
            # Concentrate inserts around one cut and reuse equal endpoint pairs.
            key = -(10**200 + j)
            l = rng.choice((-10**300, -1, 0, 1))
            r = rng.choice((2, 3, 10**500))
            job = key, l, r
            current[key] = job
        else:
            key = rng.choice(list(current))
            job = current.pop(key)
        new, script, fee = labels.script(old, height, p, job, add, True)
        other, short, same_fee = labels.script(old, height, p, job, add, False)
        assert fee == same_fee
        assert [
            (t.role, t.job) for t in labels.dump(new)] == [
            (t.role, t.job) for t in labels.dump(other)]
        check = tape.copy()
        for z, l in script:
            if l is None:
                tape.pop(z, None)
            else:
                tape[z] = l
        for z, l in short:
            if l is None:
                del check[z]
            else:
                assert z not in check
                check[z] = l
        rows, next_credit = catalogue(new, height)
        assert (unpack(new.rope) if new else []) == [ticket for _, ticket in rows]
        assert all(a < b and v < w for (a, v), (b, w) in zip(rows, rows[1:]))
        assert all(labels.locate(new, height, v) == (a, v.job) for a, v in rows)
        assert len(rows) == 3 * len(current)
        assert fee+2*next_credit <= 2*credit + 42*(height+1) + 1
        assert len(script) <= 2*fee
        assert tape == check == dict(labels.encode(new, height, p, k)
                                     for k in current.values())
        charged = [t for z, t in rows if t.role == 0]
        jobs = [(a, b) for _, a, b in current.values()]
        assert len(charged) == len(jobs)
        left = min((a for a, _ in jobs), default=0)
        value = greedy(jobs, left, left)[0]
        assert value == greedy([(l, z//p) for z, l in tape.items()])[0]
        check_listing(new, height, {k: j[1:] for k, j in current.items()}, value)
        credit = next_credit
        issued += len(script)
        changes += 1
        if len(script) > 25:
            rebuilds += 1
        old = new
    assert rebuilds > 0
    print(f"Checked all labels and potentials on {changes} edits, "
          f"{issued} inner writes and {rebuilds} scripts longer than 25")


def sparse_listing():
    """Thousands of candidates with optima from two to the full set."""
    n = 4096
    h = 2*((n+1).bit_length()+1) + 4
    for block in (n, 256, 4, 1):
        # In a block all jobs coincide. Adjacent blocks touch.
        jobs = [(i, i//block, i//block+1) for i in range(n)]
        t = labels.build(h, sorted(e for j in jobs for e in labels.tickets(j)))
        assert unpack(t.rope) == list(labels.dump(t))
        chosen, visits = labels.listing(t)
        expected = [job for i, job in enumerate(jobs) if i % block < 2]
        assert chosen == expected[::-1]
        assert visits+1 <= 12*labels.listing_size(n, len(chosen))
        print(f"Listing {len(chosen)} of {n} jobs visited {visits} nodes")


def history(initial, ops, literal=False):
    active = initial.copy()
    t = schedule.Scheduler([(i, l, r) for i, (l, r) in active.items()], literal=literal)

    def verify(ans):
        low = min((a for a, _ in active.values()), default=0)
        value = greedy(active.values(), low, low)[0]
        assert ans == t.answer == value
        assert t.selected() == check_listing(t.names, t.h, active, value)
        if len(active) <= 12:
            assert ans == exhaustive(list(active.values()))
        assert len(t.index.tape) == len(active)
        assert t.age <= t.base
        assert {x.job[0]: x.job[1:] for x in labels.dump(t.names) if x.role == 0} == active
        p = t.p
        tape = sorted(t.index.tape.items())
        assert tape == sorted(labels.encode(t.names, t.h, p, (i, l, r))
                              for i, (l, r) in active.items())
        a, _, b = t.index.triple()
        for x in (0, -p-1, p//3, 2*p+1):
            assert a(x) == scalar(p, tape, x)
            assert b(x) == residual(p, tape, 0, x)

    verify(t.answer)
    edits = 0
    for i, job in ops(active, t):
        if job is None:
            del active[i]
            ans = t.erase(i)
        else:
            active[i] = job
            ans = t.insert(i, *job)
        verify(ans)
        edits += 1
    return edits, t.writes, t.epochs


def online():
    def adversary(active, t):
        initial = active.copy()
        n = len(initial)
        for j in range(12):
            yield 0, None
            yield 0, initial[0] if (j+t.answer) % 2 else (1, n+2)
        for j in range(n):
            yield j, None
        for j in range(n-1, -1, -1):
            yield j, initial[j]

    def adaptive(active, t):
        rng = Random(3107)
        for step in range(100):
            if active and (len(active) >= 11 or rng.randrange(9) < 3 + t.answer % 4):
                yield rng.choice(list(active)), None
            else:
                i = rng.choice(sorted(set(range(12)) - active.keys()))
                if active and step % 3:
                    yield i, rng.choice(list(active.values()))
                else:
                    a = rng.choice((-10**300, -1, 1, 2))
                    yield i, (a, rng.choice((3, 4, 10**200)))

    def literal(active, t):
        for j in range(6):
            yield "q", (0, 10)
            yield "q", None

    results = [history({}, adaptive),
               history({"a": (0, 3), "b": (3, 6)}, literal, True)]
    for n in (7, 19):
        for start in ({i: (i, i+1) for i in range(n)},
                      {i: (i % 3, n+3) for i in range(n)},
                      {i: (i, 2*n-i) for i in range(n)},
                      {i: (i, i+4) for i in range(n)}):
            results.append(history(start, adversary))
    edits, writes, epochs = map(sum, zip(*results))
    print(f"Scheduler passed for {edits} requests, {writes} inner writes and {epochs} arenas")


def opaque():
    class Symbol:
        def __init__(self, value):
            self.value = value

        def __lt__(self, other):
            return self.value < other.value

        def __eq__(self, other):
            raise AssertionError("Equality used on a symbol")

    t = schedule.Scheduler()
    assert t.insert(Symbol("x"), Symbol(0), Symbol(1)) == 1
    assert t.insert(Symbol("y"), Symbol(1), Symbol(2)) == 2
    assert t.insert(Symbol("z"), Symbol(0), Symbol(2)) == 3
    assert t.insert(Symbol("v"), Symbol(0), Symbol(2)) == 3
    for err, op in ((ValueError, lambda: t.insert(Symbol("y"), Symbol(3), Symbol(4))),
                    (KeyError, lambda: t.erase(Symbol("k"))),
                    (ValueError, lambda: t.insert(Symbol("w"), Symbol(2), Symbol(2)))):
        try:
            op()
        except err:
            continue
        raise AssertionError("An illegal edit was accepted")
    assert len(t.selected()) == 3
    assert t.erase(Symbol("v")) == 3
    assert t.erase(Symbol("z")) == 2
    assert [i.value for i, _, _ in t.selected()] == ["y", "x"]
    print("Opaque comparison-only symbols, touching jobs and invalid requests passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please enable Python assertions.")
    dictionaries()
    grids()
    join_stress()
    labels_test()
    sparse_listing()
    opaque()
    online()
