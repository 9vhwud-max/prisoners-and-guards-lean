#!/usr/bin/env python3
"""Independent exhaustive check for CircuitTwinTable. Python 3.10+, stdlib.

  python -B scripts/circuit_twin.py

Use 169-bit occupancy masks. Unlike Lean, enumerate every feasible
25-bit first patch (without the insertion-only shortcut), then use
overfull windows to guide the search for up to two removed requests.
Enumeration order and the choice of a second hole are immaterial.
This is a local restoration check, not a decision of regular Hall.
"""
from collections import Counter
from itertools import product

from wing import template, require

SIDE = 13
BOX = range(SIDE * SIDE)
MID = SIDE // 2
O = MID * SIDE + MID
FLAG = tuple(1 << i for i in BOX)


def mask(points):
    return sum(FLAG[p] for p in points)


def bits(n):
    while n:
        b = n & -n
        yield b.bit_length()-1
        n ^= b


def square(p, radius):
    x, y = divmod(p, SIDE)
    return mask(i*SIDE+j for i in range(max(x-radius, 0), min(x+radius+1, SIDE))
                for j in range(max(y-radius, 0), min(y+radius+1, SIDE)))


WINDOW = [square(p, 1) for p in BOX]
ZONE = [square(p, 2) for p in BOX]


def legal_after(occupied, p):
    """Only centres in the window of the site just set could fail."""
    for z in bits(occupied & WINDOW[p]):
        if (occupied & WINDOW[z]).bit_count() > 5:
            return False
    return True


def extensions(occupied, options):
    """Every feasible subset of options, retaining all forced cells."""
    yield occupied
    while options:
        b = options & -options
        options ^= b
        if legal_after(occupied | b, b.bit_length()-1):
            yield from extensions(occupied | b, options)


def affordable(old, occupied, hole):
    """After restoring the hole every overload needs a deletion in its
    own closed window. This includes deleting the centre itself."""
    def attempt(on, budget):
        for z in bits(on & WINDOW[hole]):
            inside = on & WINDOW[z]
            if inside.bit_count() <= 5:
                continue
            if not budget:
                return False
            candidates = inside & ~old
            if inside.bit_count() > 5+budget:
                candidates &= FLAG[z]
            return any(attempt(on ^ FLAG[d], budget-1) for d in bits(candidates))
        return True

    return attempt(occupied | FLAG[hole], 2)


def offset(p):
    x, y = divmod(p, SIDE)
    return x-MID, y-MID


ORDER = [p for p in bits(ZONE[O]) if p != O]


def check(x, y, left, stats):
    old = mask(p for p in BOX if template(x+offset(p)[0], y+offset(p)[1]))
    if not old & FLAG[O]:
        stats["blank"] += 1
        return
    stats["roots"] += 1
    require(all(legal_after(old, z) for z in bits(old)), "invalid reference")
    forced = 0
    for p in bits(old):
        i, j = offset(p)
        if i+j < 0 or (i+j == 0 and (i < 0 if left else i > 0)):
            forced |= FLAG[p]

    def neighbour(fixed, p):
        for extra in extensions(fixed, ZONE[p] & ~(ZONE[O] | forced)):
            stats["extensions"] += 1
            if not affordable(old, extra, p):
                return False
        return True

    for occ in extensions(forced, ZONE[O] & ~(forced | FLAG[O])):
        stats["patches"] += 1
        if affordable(old, occ, O):
            continue
        stats["second"] += 1
        require(any((old & ~occ & FLAG[p]) and neighbour(occ, p) for p in ORDER),
                ("unchecked patch", x, y, left, list(map(offset, bits(occ & ZONE[O])))))


def main():
    totals = Counter()
    for left in (True, False):
        stats = Counter()
        for d, t in product(range(-18, 5) if left else range(4, 19), range(10, 20)):
            check(t+max(d, 0), t+max(-d, 0), left, stats)
        print("left" if left else "right", dict(sorted(stats.items())), flush=True)
        totals.update(stats)
    require(totals["roots"] + totals["blank"] == 380, "wrong phase range")
    require(totals["patches"] == 335417 and totals["second"] == 53,
            "wrong first-patch census")
    print(f"PASS: {totals['roots']} occupied frontier types; {totals['patches']} patches; "
          f"{totals['second']} need a second hole; {totals['extensions']} extension "
          "tests. Restoration costs at most two.")


if __name__ == "__main__":
    main()
