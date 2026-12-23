"""Independent specification by direct filtering and quadratic dynamic programming."""


def answer(permutation, rectangle):
    left, right, low, high = rectangle
    inside = [value for index, value in enumerate(permutation, start=1)
              if left <= index <= right and low <= value <= high]
    best = []
    for i, value in enumerate(inside):
        best.append(1 + max((best[j] for j in range(i) if inside[j] < value), default=0))
    return max(best, default=0)


def check_reports(permutation, queries, lengths, emitted):
    """Check membership, strict order, shape and output boundaries."""
    positions = {value: i for i, value in enumerate(permutation, start=1)}
    first = 0
    for box, length in zip(queries, lengths, strict=True):
        l, r, a, b = box
        chain = emitted[first:first+length]
        if len(chain) != length:
            raise AssertionError((permutation, box, length, chain))
        last_index = l-1
        last_value = a-1
        for y in chain:
            i = positions.get(y, -1)
            if not (last_index < i <= r and last_value < y <= b):
                raise AssertionError((permutation, box, length, chain))
            last_index, last_value = i, y
        first += length
    if first != len(emitted):
        raise AssertionError("trailing output")
