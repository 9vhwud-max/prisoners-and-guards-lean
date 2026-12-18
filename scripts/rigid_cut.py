#!/usr/bin/env python3
"""Independent local probe for the 33 exceptional types.

Run: python scripts/rigid_cut.py  (Python 3.10+, standard library).
The Lean check in RigidCutProbe.lean uses ordered triples with possible
duplicates. Here we instead enumerate unordered sets of genuine holes
and cache each insertion pattern's overfull windows before deletions.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product

from wing import EXCEPTIONS, require, template


def square(p, radius):
    x, y = p
    return {(x+i, y+j) for i, j in product(range(-radius, radius+1), repeat=2)}


def probe(root, tally):
    ring = square(root, 2)
    outer = square(root, 6)
    old = {v for v in outer if template(*v)}
    require(root not in old, ("expected a blank", root))
    slots = sorted(square(root, 4) - old - {root})

    @cache
    def overfull(extra):
        # No tested window reads outside the radius-six halo.
        full = extra | old
        centres = set.union(*(square(p, 1) for p in extra))
        result = []
        for c in full & centres:
            around = square(c, 1) & full
            if len(around) > 5:
                result.append((c, around))
        return result

    def valid(holes, *extra):
        return all(c in holes or len(window-holes) <= 5
                   for c, window in overfull(frozenset((root, *extra))))

    near = sorted(old & ring)
    require(not valid(set()), ("free insertion", root))
    for q in near:
        require(not valid({q}), ("single payment", root, q))
        tally["one"] += 1

    def test(holes):
        size = len(holes)
        tally[size, "all"] += 1
        if not valid(holes):
            return
        others = [z for z in slots if valid(holes, z)]
        tally[size, len(others)] += 1
        for z, w in combinations(others, 2):
            require(not valid(holes, z, w), ("legal triple", root, holes, z, w))

    far = old - ring
    for q, r in combinations(near, 2):
        test({q, r})
        for s in far:
            test({q, r, s})
    for holes in combinations(near, 3):
        test(set(holes))
    overfull.cache_clear()


def verify():
    tally = Counter()
    for d, mask in enumerate(EXCEPTIONS, -2):
        for t in range(10):
            if (mask >> t) & 1:
                p = (10+t+max(d, 0), 10+t+max(-d, 0))
                probe(p, tally)
                tally["roots"] += 1
    require(tally["roots"] == 33, "wrong number of exceptional types")
    print("roots:", tally["roots"], "single deletions excluded:", tally["one"])
    for size in (2, 3):
        row = {peers: tally[size, peers] for peers in range(81) if tally[size, peers]}
        print("holes:", size, "tested:", tally[size, "all"],
              "feasible roots by peer count:", row)
    print("PASS: no exceptional triple survives with at most three local holes.")


if __name__ == "__main__":
    verify()
