#!/usr/bin/env python3
"""Check the constants of the stopping and all-width arguments, using rationals."""
from math import factorial
from fractions import Fraction as F
from pathlib import Path
from lzma import open as xz_open
import sys


def check(b):
    if not b:
        raise ArithmeticError("constant check failed")


def log_ratio(z):
    # Enclose ln((1+z)/(1-z)) with 14 positive terms and a geometric bound.
    check(0 < z < 1)
    a = 2 * sum(z ** (2*j + 1) / (2*j + 1) for j in range(14))
    return a, a + 2 * z**29 / (29 * (1 - z*z))


def main():
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else (
        Path(__file__).resolve().parents[1] / "data" / "walk.txt.xz"
    )
    with (xz_open if path.suffix == ".xz" else open)(path, "rt") as f:
        params = list(map(int, (f.readline() + f.readline()).split()))
    check(params == [240, 40, 12, 3518437208883, 4096270151698,
                     4, 4323911652122, 4360821545986])
    alpha, rho, m0, m1 = (F(params[i], 2**42) for i in [3, 4, 6, 7])
    check(F(1, 2) < alpha < 1 and F(1, 2) < rho < m0 < m1 < 1)
    check(3 * alpha > 1 and (m0/rho)**32 > 4)
    check(F(2, 31 * 3**31) / (1-F(1, 9)) < F(1, 2**42))
    check(F(2, factorial(17)) < F(1, 2**42))  # 2 / 17!
    lo, hi = log_ratio(F(1, 3))
    neg_lo, _ = log_ratio((1 - rho) / (1 + rho))
    check(lo > F(1, 2) and neg_lo > 0)
    compression = hi / (2 * neg_lo)
    family = 1 / (2 - 1 / lo)
    total = compression + family
    for label, x, printed in [
        ("compression", compression, 4875575498847),
        ("prescribed family", family, 1794349724782),
        ("sum", total, 6669925223628),
    ]:
        check(x < F(printed, 10**12))
        print(f"{label} < {printed // 10**12}.{printed % 10**12:012d}")
    check(total + F(1, 20000) < F(667, 100))
    print("PASS including the stopping factor, interval remainders and final slack")


if __name__ == "__main__":
    main()
