"""Run the offline controller around the cold interpreter."""
from math import isqrt

from oracle import answer


def sweep(p, queries, call):
    """Return the worker step count and the number of empty intersections."""
    n = len(p)
    assert len(queries) <= n
    h = (n+1).bit_length()
    depth = max(min(h, 2), h-isqrt(2*h)-1-5*(h+1).bit_length())
    steps, (d,) = call([])
    assert d == 2**depth
    values = [None] * len(queries)
    jobs = 0
    for i in range(n//d+1):
        selected = [(j, q) for j, q in enumerate(queries) if (q[0]-1)//d == i]
        for start in range(0, len(selected), d):
            job = selected[start:start+d]
            spent, result = call([q for j, q in job])
            jobs += 1
            steps += spent
            for (j, q), k in zip(job, result, strict=True):
                if values[j] is not None:
                    raise AssertionError("repeated output slot")
                values[j] = k
    assert jobs <= 2*(2**(h-depth))
    expected = [answer(p, q) for q in queries]
    if values != expected:
        raise AssertionError((p, queries, expected, values))
    return steps, values.count(0)
