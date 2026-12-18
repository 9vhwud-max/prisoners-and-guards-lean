#!/usr/bin/env python3
"""Recheck active cuts and exact folded losses on three real boards.

Run: python scripts/fold_example.py (Python 3.10+, standard library).
The folded legality test enumerates all affected centres modulo (10,10).
No crop or stand-alone board rule is used on the periodic lift.
"""
from itertools import product

from compensation import example
from regular_patch import regular
from surplus import audit
from wing import EXCEPTIONS, require, template

N = 120
CASES = {
    "small": (
        {(16, 23), (16, 25), (26, 29), (26, 31)},
        {(15, 24), (17, 24), (25, 30), (27, 30)},
        (15, 22), (16, 23), 0, 0),
    "marked": (
        {(16, 19), (16, 21), (29, 21), (31, 21), (25, 24),
         (27, 24), (28, 24), (29, 24), (28, 26), (26, 27)},
        {(15, 20), (17, 20), (30, 20), (30, 22), (26, 23),
         (28, 23), (28, 25), (29, 25), (25, 26), (27, 26)},
        (25, 28), (26, 27), 6, 0),
    "paid": (
        {(14, 15), (24, 23)}, {(14, 14), (14, 16), (24, 22), (24, 24)},
        (13, 14), (24, 23), 2, 1),
}


def window(p):
    return {(p[0]+i, p[1]+j) for i, j in product((-1, 0, 1), repeat=2)}


def key(p):
    return p[0]-p[1], p[1] % 10


def marked(p):
    d = p[0]-p[1]
    return -2 <= d <= 7 and (EXCEPTIONS[d+2] >> (min(p) % 10)) & 1


def overloads(add, delete):
    """Intersections with a newly occupied site suffice by monotonicity."""
    on, off = set(map(key, add)), set(map(key, delete))
    require(not (on & off), "class clash")

    def bit(p):
        return key(p) in on or (key(p) not in off and bool(template(*p)))

    return {c: sum(map(bit, window(c))) for c in set.union(*map(window, add))
            if bit(c) and sum(map(bit, window(c))) > 5}


def verify(label, add, delete, centre, drop, marks, saving):
    board = example(N, "repaired")
    old = {(x, y) for y, row in enumerate(board) for x, v in enumerate(row) if v}
    require(not old & add and delete <= old, "bad source edits")
    for x, y in add | delete:
        require(regular(N, (x, y)) and max(x, y)*2 < N, "outside NW")
        board[y][x] ^= 1
    new = (old | add) - delete
    require(audit(board) == len(new), "illegal source or wrong mass")
    require(sum(map(marked, add)) == marks, "exception count")
    edges = {(p, q) for p in add for q in delete for z in window(p) & window(q)
             if z in old | new and len(window(z) & (old | new)) > 5
             and (z in old or z == p) and (z in new or z == q)}
    require({q for _, q in edges} == delete, "unused deletion")
    # Independent Hall check by all subsets, including the empty one.
    for keep in product((False, True), repeat=len(add)):
        selected = {p for p, k in zip(sorted(add), keep) if k}
        require(len({q for p, q in edges if p in selected}) >= len(selected), "Hall failure")
    require(len(set(map(key, add))) == len(add), "repeated addition")
    require(len(delete)-len(set(map(key, delete))) == saving, "wrong savings")
    require(overloads(add, delete).get(centre) == 6, "missing overload")
    require(drop in add and not overloads(add - {drop}, delete), "bad repair")
    print(f"{label}: legal W_{N} edit, |A|={len(add)}, |N|={len(delete)}, "
          f"marked={marks}, saved={saving}, minimum drops=1, "
          f"source gain={len(add)-len(delete)}, lifted gain={len(add)-len(delete)+saving-1}")


if __name__ == "__main__":
    for label, data in CASES.items():
        verify(label, *data)
