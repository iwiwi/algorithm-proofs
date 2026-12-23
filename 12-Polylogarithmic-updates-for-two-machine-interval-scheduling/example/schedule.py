"""A readable implementation of the online two-machine scheduler."""

import labels
from tree import Index


class Scheduler:
    """Initialize from triples (handle, start, finish).

    Handles and times each need a fixed total order. They may belong to
    separate alphabets. Only less-than is used. The answer is cached.

    With literal=True the inner script repeats all relabelled jobs as
    in the proof. The default omits redundant writes.
    """

    def __init__(self, initial=(), *, literal=False):
        self.literal = literal
        self.epochs = self.writes = 0
        jobs = sorted(initial, key=lambda j: j[0])
        for k, (i, l, r) in enumerate(jobs):
            if not l < r:
                raise ValueError("An interval must have positive length")
            if k and labels.same(jobs[k-1][0], i):
                raise ValueError("Duplicate handle")
        self._start(jobs)

    def _start(self, jobs):
        self.epochs += 1
        self.age = 0
        self.base = len(jobs)
        self.h = 2*((self.base+1).bit_length()+1) + 4
        self.p = 1 << (self.h + 3)
        data = sorted(t for j in jobs for t in labels.tickets(j))
        self.names = labels.build(self.h, data)
        tape = dict(labels.encode(self.names, self.h, self.p, j) for j in jobs)
        self.index = Index(self.p, tape)
        self.answer = self.index.answer()

    def _lookup(self, i):
        key = labels.Ticket((i, None, None), 0)
        return labels.locate(self.names, self.h, key)

    def _edit(self, job, add):
        if self.age == self.base:
            live = [k.job for k in labels.dump(self.names)
                    if k.role == 0 and not labels.same(k.job[0], job[0])]
            if add:
                live.append(job)
            self._start(live)
        else:
            self.age += 1
            self.names, edits, _ = labels.script(
                self.names, self.h, self.p, job, add, self.literal)
            for z, value in edits:
                self.index.write(z, value)
            self.writes += len(edits)
            self.answer = self.index.answer()
        return self.answer

    def insert(self, i, l, r):
        if not l < r:
            raise ValueError("An interval must have positive length")
        if self._lookup(i) is not None:
            raise ValueError("Duplicate handle")
        return self._edit((i, l, r), True)

    def erase(self, i):
        known = self._lookup(i)
        if known is None:
            raise KeyError(i)
        return self._edit(known[1], False)

    def selected(self):
        """Materialize one optimum subset as (handle, start, finish) triples."""
        jobs, visits = labels.listing(self.names)
        assert len(jobs) == self.answer
        assert visits+1 <= 12*labels.listing_size(labels.count(self.names)//3, self.answer)
        return jobs
