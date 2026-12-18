#!/usr/bin/env python3
"""Independent finite obstruction check (standard library, Python 3.10+).

Run python scripts/cluster.py [4|5].  Budget four is Lean-certified.
Unlike Lean, memoize unordered states, test windows by intersecting sets
and choose the lexicographically first under-supported singleton. A
failed search means only that this decision procedure is inconclusive.
"""
import argparse
from functools import cache

from rigid_cut import square
from wing import EXCEPTIONS, require, template


@cache
def window(p):
    return frozenset(square(p, 1))


@cache
def radius_two(p):
    return frozenset(square(p, 2))


@cache
def old(c):
    return frozenset(p for p in window(c) if template(*p))


@cache
def blanks(q):
    return frozenset(p for p in radius_two(q) if not template(*p))


def verify(root, budget):
    seen = set()

    def visit(add, delete):
        key = (add, delete)
        if key in seen:
            return
        seen.add(key)
        require(len(add) + len(delete) <= 2 * budget + 1, ("fuel", key))
        require(all(min(p) >= 2 for p in add | delete), ("margin", key))
        for p in sorted(add):
            for c in sorted((window(p) & add) | (old(p) - delete)):
                options = old(c) - delete
                if len(options) + len(window(c) & add) > 5:
                    if len(delete) < budget:
                        for q in options:
                            visit(add, delete | {q})
                    return

        # A strict reversal either identifies a new peer, or the present
        # edits have exhausted what this test can exclude.
        focus = delete
        for q in sorted(delete):
            if len(radius_two(q) & add) <= 1:
                focus = frozenset({q})
                break
        require(bool(focus), ("free insertion", key))
        region = frozenset.union(*(radius_two(q) for q in focus))
        require(len(add & region) <= len(focus), ("unresolved", key))
        peers = frozenset.union(*(blanks(q) for q in focus)) - add
        for p in peers:
            visit(add | {p}, delete)

    visit(frozenset({root}), frozenset())
    return len(seen)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("budget", type=int, nargs="?", choices=[4, 5], default=4)
    budget = parser.parse_args().budget
    counts = []
    for d, mask in enumerate(EXCEPTIONS, -2):
        for t in range(10):
            if (mask >> t) & 1:
                root = (30 + t + max(d, 0), 30 + t + max(-d, 0))
                require(not template(*root), ("not blank", root))
                counts.append(verify(root, budget))
    require(len(counts) == 33, "wrong number of roots")
    print(f"PASS budget={budget} roots={len(counts)} distinct_states={sum(counts)}"
          f" min={min(counts)} max={max(counts)}")


if __name__ == "__main__":
    main()
