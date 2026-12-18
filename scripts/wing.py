#!/usr/bin/env python3
"""Independently check the signed-offset phase census (standard library).

Run: python scripts/wing.py
d = x-y in reflected quadrant coordinates; t = min(x,y) modulo ten
after the corner phase shift. Columns give t values, not populations.
The Hall theorem uses only an implication from a violating set to one
of the remaining types; the table does not claim any violations exist.
"""
from itertools import product

MASKS = (223, 288, 255, 458, 21, 511, 160, 415, 373, 170)
EXCEPTIONS = (72, 80, 72, 153, 722, 274, 597, 338, 586, 258)


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def vertical(x, y):
    return (1, 0, 1, 1-y % 2, 1-y % 2)[x % 5]


def horizontal(x, y):
    return vertical(y, x)


def template(x, y):
    d = x-y
    if abs(d) <= 4:
        return (MASKS[min(x, y) % 10] >> (4+d)) & 1
    return (vertical if d < 0 else horizontal)(x, y)


def row(d, t):
    x, y = 10+t+max(d, 0), 10+t+max(-d, 0)
    if template(x, y):
        return (False,)*6
    halo = [(x+i, y+j) for i, j in product(range(-2, 3), repeat=2)]
    old = all((x <= y) == (u <= v)
              and template(u, v) == (vertical if u <= v else horizontal)(u, v)
              for u, v in halo)
    left = d <= 0 and all(vertical(u, v) <= template(u, v) for u, v in halo)
    right = d >= 6 and all(horizontal(u, v) <= template(u, v) for u, v in halo)
    joint = left or (right and d >= 7)
    if left:
        require(all(u-v <= 3 or not vertical(u, v) for u, v in halo),
                ("left target", d, t))
    if right and d >= 7:
        require(all(u-v >= 4 or not horizontal(u, v) for u, v in halo),
                ("right target", d, t))
    require(old == (d <= -4 or d >= 9 or (d >= 6 and t == 6) or (d, t) == (8, 3)),
            ("exact", d, t))
    require(left == (d <= -3 or (d in (-2, 0) and t in (1, 9))
                     or (d == -1 and t in (1, 8))), ("left", d, t))
    require(right == (d >= 8 or (d == 7 and t in (4, 6)) or (d, t) == (6, 6)),
            ("right", d, t))
    return True, old, left, right, joint, not joint


def main():
    keys = ("blank", "exact", "left", "right", "joint", "remaining")
    totals = [0]*len(keys)
    print("  d " + " ".join(f"{key:>10}" for key in keys) + "   mask")
    for d in range(-3, 9):
        results = [row(d, t) for t in range(10)]
        columns = [[t for t, flag in enumerate(bits) if flag] for bits in zip(*results)]
        mask = sum(1 << t for t in columns[-1])
        expected = EXCEPTIONS[d+2] if -2 <= d <= 7 else 0
        require(mask == expected, ("exception mask", d, mask, expected))
        for i, col in enumerate(columns):
            totals[i] += len(col)
        labels = ["".join(map(str, col)) or "-" for col in columns]
        print(f"{d:3} " + " ".join(f"{s:>10}" for s in labels) + f"  {mask:5}")
    require(totals == [49, 4, 10, 7, 16, 33], ("totals", totals))
    print("tot " + " ".join(f"{s:10}" for s in totals))
    # Outside the twelve offsets the full 5x5 halo lies in a single
    # stripe region. Check both transition points and an extra period.
    for d in (*range(-14, -3), *range(9, 20)):
        for t in range(10):
            require(not row(d, t)[-1], ("outside", d, t))
    print("remaining masks (-2..7):", *EXCEPTIONS)


if __name__ == "__main__":
    main()
