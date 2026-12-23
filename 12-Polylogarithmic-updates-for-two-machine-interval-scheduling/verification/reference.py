"""Dense finite oracles for the differential tests."""

from bisect import bisect_right


class Lift:
    """A monotone degree-one lift given by one turn of values."""

    __slots__ = ("values", "period")

    def __init__(self, values):
        self.values = tuple(values)
        self.period = len(self.values)
        assert all(x <= y for x, y in zip(self.values, self.values[1:]))
        assert self.values[-1] <= self.values[0] + self.period

    def __call__(self, x):
        q, r = divmod(x, self.period)
        return self.values[r] + q * self.period

    def after(self, other):
        return Lift(self(x) for x in other.values)

    def adj(self, y):
        k = (y - self.values[0]) // self.period
        x = bisect_right(self.values, y - k * self.period) - 1 + k * self.period
        assert self(x) <= y < self(x + 1)
        return x

    def tip(self, x):
        return self.adj(self(x))

    def floor(self, y):
        return self(self.adj(y))

    def rising(self, x):
        return self(x) < self(x + 1)


def scalar(p, tape, x):
    for key, l in tape:
        x = min(x, key // p - p - p * ((l - x) // p))
    return x


def residual(p, tape, mark, x):
    """Direct marked scan, used as a mathematical oracle in these tests."""
    for key, l in tape:
        r0 = key // p - p
        prev = mark + p * ((l - mark) // p)
        x = min(x, max(r0, prev) - p * ((l - x) // p))
        mark = min(mark, r0 - p * ((l - mark) // p))
    return x


def maps(p, tape):
    return (Lift(scalar(p, tape, x) for x in range(p)),
            Lift(residual(p, tape, x, x) for x in range(p)))


def ray_map(p, rays):
    return Lift(min([x] + [v - p * ((u - x) // p) for u, v in rays.items()])
                for x in range(p))
