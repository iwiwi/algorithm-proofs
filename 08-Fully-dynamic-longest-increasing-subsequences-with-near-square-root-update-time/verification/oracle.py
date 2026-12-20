"""Independent O(n^2)-time O(n)-space reference. No block or patience code."""

def quadratic(seq):
    ending = [1] * len(seq)
    for i, value in enumerate(seq):
        for j in range(i):
            if seq[j] < value:
                ending[i] = max(ending[i], ending[j] + 1)
    return max(ending, default=0)


def update(seq, operation):
    op, i, *args = operation
    if op == "i":
        assert 0 <= i <= len(seq) and len(args) == 1
        seq.insert(i, args[0])
    elif op == "d":
        assert 0 <= i < len(seq) and not args
        del seq[i]
    elif op == "s":
        assert 0 <= i < len(seq) and len(args) == 1
        seq[i] = args[0]
    else:
        raise ValueError(operation)
    return quadratic(seq)
