#!/usr/bin/env python3
"""Diagonal seam construction for ordinary square kings graphs, n >= 20.

python scripts/surplus.py                    # verify small representatives
python scripts/surplus.py 43                 # draw and audit a square
python scripts/surplus.py 1000000 --count    # formula only; not the optimum

A bit set to one represents a prisoner. This verifier uses absolute distances
from the four sides, not Lean's recursive decomposition into ten-layer arms.
The tiny changes where the diagonals meet are listed below as cell toggles.
"""
import argparse


# Offset d from the diagonal occupies bit 4+d, -4 <= d <= 4.
SEAM = (223, 288, 255, 458, 21, 511, 160, 415, 373, 170)

# For the central r by r square, toggle the following (column, row) cells.
# Here r = 20 + n % 20. These are finite witnesses, not solver dependencies.
PATCHES = {
    20: frozenset([(9, 7), (8, 8), (9, 9), (8, 10), (9, 11), (7, 13),
                    (9, 14)]),
    21: frozenset([(9, 6), (9, 7), (9, 8), (9, 10), (9, 12), (9, 13),
                    (9, 14)]),
    22: frozenset([(10, 4), (11, 4), (12, 4), (10, 5), (12, 5), (10, 6),
                    (10, 7), (11, 7), (10, 9), (11, 9), (9, 10), (11, 10),
                    (10, 12), (11, 12), (10, 13), (10, 15)]),
    23: frozenset(),
    24: frozenset([(10, 8), (11, 8), (10, 10), (11, 10), (10, 11), (11, 11),
                    (11, 12), (10, 13), (10, 14), (11, 14), (10, 15), (10, 16),
                    (11, 16)]),
    25: frozenset([(11, 11), (13, 11), (10, 12), (12, 12), (14, 12), (11, 13),
                    (13, 13)]),
    26: frozenset([(12, 7), (13, 11), (12, 14), (13, 16)]),
    27: frozenset([(13, 10), (13, 12), (13, 14), (13, 16)]),
    28: frozenset([(14, 7), (14, 9), (14, 10), (14, 12), (14, 13), (14, 14),
                    (14, 15), (14, 16), (14, 17)]),
    29: frozenset(),
    30: frozenset([(14, 10), (12, 11), (14, 13), (13, 14), (14, 15), (13, 16),
                    (14, 17)]),
    31: frozenset([(16, 10), (17, 10), (17, 11), (16, 12), (17, 12), (16, 13),
                    (17, 13), (14, 14), (15, 14), (16, 14), (17, 14), (16, 15),
                    (17, 15), (15, 16), (16, 16), (17, 16), (17, 17), (16, 18),
                    (13, 20), (14, 20)]),
    32: frozenset([(14, 9), (14, 10), (15, 10), (16, 12), (14, 14), (15, 14),
                    (16, 14), (16, 16), (15, 17), (16, 17), (16, 18), (16, 20)]),
    33: frozenset([(16, 10), (16, 11), (15, 12), (17, 12), (15, 14), (17, 14),
                    (16, 15), (16, 17), (15, 18), (17, 18), (16, 19), (15, 21)]),
    34: frozenset([(15, 13), (15, 14), (16, 14), (15, 15), (16, 16), (15, 17),
                    (16, 17), (16, 18), (17, 18), (15, 19), (16, 19), (18, 19),
                    (15, 20), (16, 20), (17, 20)]),
    35: frozenset(),
    36: frozenset([(18, 14), (17, 16), (18, 19), (18, 23)]),
    37: frozenset([(18, 13), (18, 14), (18, 15), (18, 18), (18, 24)]),
    38: frozenset([(19, 12), (18, 13), (18, 14), (19, 14), (18, 15), (19, 15),
                    (18, 16), (19, 16), (19, 17), (19, 18), (19, 19)]),
    39: frozenset(),
}

# C_r = 3*r*r + r - 5*size(ordinary seed), indexed by n modulo 20.
DEFICIT = (35, 34, 44, 20, 37, 20, 34, 34, 35, 27,
           35, 29, 44, 30, 37, 25, 34, 34, 35, 32)


def cell(n, i, j, cut=True):
    """Random access at a valid zero-based column i and row j, n >= 20."""
    x, y = min(i, n - 1 - i), min(j, n - 1 - j)
    t, d = min(x, y), x - y
    # Phase shift in the NE and SW quadrants of even boards only.
    q = 5 if n % 2 == 0 and (i != x) != (j != y) else 0
    if cut and (x, y) in (((0, 0), (2, 1), (4, 1)) if q else ((6, 0),)):
        return 0
    if abs(d) <= 4:
        bit = (SEAM[(t + q) % 10] >> (4 + d)) & 1
    else:
        p = (1 + max(x, y) + q) % 2
        bit = (1, 0, 1, p, p)[t % 5]
    r = 20 + n % 20
    k = (n - r) // 2
    return bit ^ int((i - k, j - k) in PATCHES[r])


def board(n, cut=True):
    if n < 20:
        raise ValueError("this construction starts at n=20")
    return [[cell(n, i, j, cut) for i in range(n)] for j in range(n)]


def count(n):
    """Exact size of the construction, without allocating any board."""
    if n < 20:
        raise ValueError("this construction starts at n=20")
    return (3 * n * n + n - DEFICIT[n % 20]) // 5


def audit(a, cut=True):
    """Check actual neighbours: half the degree, or four for embedded cells."""
    n = len(a)
    for j, row in enumerate(a):
        for i, bit in enumerate(row):
            if not bit:
                continue
            neighbours = [
                a[y][x]
                for x in range(max(0, i - 1), min(n, i + 2))
                for y in range(max(0, j - 1), min(n, j + 2))
                if x != i or y != j
            ]
            if sum(neighbours) > (len(neighbours) // 2 if cut else 4):
                raise AssertionError(("neighbourhood", n, cut, i, j))
    return sum(map(sum, a))


def verify():
    # Check all twenty seeds and their first two joins, and compare the
    # distance-based implementation against the recursive counts.
    raw = {}
    for n in range(20, 80):
        raw[n] = audit(board(n, False), False)
        s = audit(board(n))
        if raw[n] - s != (4 if n % 2 else 8):
            raise AssertionError(("exterior", n))
        if n >= 40 and raw[n] - raw[n - 20] != 24 * n - 236:
            raise AssertionError(("ten layers", n))
        if 3 * n * n + n - 5 * s != DEFICIT[n % 20] or count(n) != s:
            raise AssertionError(("count", n))
        if 5 * s + 44 < 3 * n * n + n:
            raise AssertionError(("surplus", n))
    print("PASS: embedded and ordinary boards, counts, seams and cuts (20..79).")
    print("Bound: 5 P(n,n) >= 3 n^2 + n - 44 for n >= 20.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int)
    parser.add_argument("--count", action="store_true", help="print size without drawing")
    args = parser.parse_args()
    if args.n is None:
        if args.count:
            parser.error("specify n with --count")
        verify()
        return
    n = args.n
    if n < 20:
        parser.error("n must be at least 20")
    s = count(n)
    if not args.count:
        a = board(n)
        if audit(a) != s:
            raise AssertionError(("count", n))
        for row in a:
            print("".join(".#"[v] for v in row))
    print(f"n={n}, prisoners={s}, guards={n*n-s}, 5s-3n^2={5*s-3*n*n}")


if __name__ == "__main__":
    main()
