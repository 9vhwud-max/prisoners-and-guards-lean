#!/usr/bin/env python3
"""Independent replay of the seven-payment bound (no external packages).

Use immutable sets and lexicographic order, rescanning *every* known
window. The search is relative to a marked request after normalization.
Lean does not read this file or require a particular node count.
"""
from functools import cache

from circuit_block import marked
from cluster import blanks, old, radius_two, window
from wing import require, template


@cache
def centres(p):
    return (p, *sorted(window(p) - {p}))


def check(root):
    budget = 6
    visits = 0

    def visit(add, delete, no_add, no_delete):
        nonlocal visits
        visits += 1
        remaining = budget - len(delete)
        require(remaining >= 0 and len(add) + len(delete) <= 2 * budget + 1,
                ("exhaustion", add, delete))
        for p in sorted(add):
            # An inserted centre cannot itself be removed by a subsequent
            # deletion. Each remaining deletion relieves it by at most one.
            if len(old(p) - delete) + len(add & window(p)) > 5 + remaining:
                return
            for c in centres(p):
                if c not in add and (c in delete or not template(*c)):
                    continue
                available = old(c) - delete
                if len(available) + len(window(c) & add) <= 5:
                    continue
                if remaining:
                    for q in sorted(available - no_delete):
                        visit(add, delete | {q}, no_add, no_delete)
                        no_delete = no_delete | {q}
                return
        # Select a singleton whenever possible, or all known holes.
        focus = delete
        for q in sorted(delete):
            if len(add & radius_two(q)) < 2:
                focus = frozenset({q})
                break
        require(focus and len(add & frozenset.union(*(radius_two(q) for q in focus)))
                <= len(focus), ("unresolved", add, delete))
        candidates = frozenset.union(*(blanks(q) for q in focus)) - add - no_add
        for x in sorted(candidates):
            if len(old(x) - delete) + len(add & window(x)) <= 4 + remaining:
                visit(add | {x}, delete, no_add, no_delete)
            no_add = no_add | {x}

    visit(frozenset({root}), frozenset(), frozenset(), frozenset())
    return visits


def main():
    roots = [(30+t+max(d, 0), 30+t+max(-d, 0)) for d in range(-2, 8)
             for t in range(10) if marked((30+t+max(d, 0), 30+t+max(-d, 0)))]
    require(len(roots) == 33 and all(not template(*p) for p in roots), "root census")
    counts = [check(p) for p in roots]
    print(f"PASS: budget=6 roots={len(counts)} visits={sum(counts)}"
          f" min={min(counts)} max={max(counts)}")


if __name__ == "__main__":
    main()
