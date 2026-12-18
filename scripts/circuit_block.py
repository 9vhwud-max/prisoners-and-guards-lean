#!/usr/bin/env python3
"""Check strict active expansion examples (Python 3.10+, standard library).

  python scripts/circuit_block.py
  python scripts/circuit_block.py --search

The default checks two ordinary legal boards and every nonempty cut
inside their requests. The optional independent search also checks the
local obstruction at all 33 marked types with a four-hole budget.
"""
import argparse
from itertools import combinations

from cluster import blanks, old, window
from fold_loss import prune, sample
from wing import EXCEPTIONS, require, template


def marked(p):
    x, y = p
    return -2 <= x-y <= 7 and bool(EXCEPTIONS[x-y+2] & (1 << (min(p) % 10)))


def board_check(additions, holes, marks):
    board = sample("repaired", 140)
    for x, y in additions | holes:
        require(board[y][x] == int((x, y) in holes), ("wrong initial bit", x, y))
        board[y][x] ^= 1
    require(prune(board, None) == (additions, holes), "full active cut")
    require(len(additions) == len(holes) and sum(map(marked, additions)) == marks,
            "expected a tight cut with the stated marks")
    checked = 0
    for size in range(1, len(additions)+1):
        for points in combinations(sorted(additions), size):
            q, active = prune(board, set(points))
            require(len(active) >= max(2, size), ("deficiency", q))
            if marks and size <= 4:
                require(size < len(active), ("no spare hole", q, active))
            checked += 1
    return checked


def restoration_table(side, add, holes):
    """Exhaust every subset. An overload must see a newly restored site."""
    board = sample("repaired", side)
    for x, y in set(add) | set(holes):
        require(board[y][x] == int((x, y) in holes), ("wrong polarity", x, y))
        board[y][x] ^= 1
    require(prune(board, None)[0] == set(add), "unexpected requests")
    initial = {(x, y) for y, row in enumerate(board) for x, v in enumerate(row) if v}
    drops = [set(s) for k in range(len(add)+1) for s in combinations(add, k)]
    table = {}
    for mask in range(1 << len(holes)):
        restored = {p for i, p in enumerate(holes) if mask & (1 << i)}
        centres = set().union(*(window(p) for p in restored))
        for d in drops:
            occupied = (initial - d) | restored
            if all(len(window(p) & occupied) <= 5 for p in centres & occupied):
                table[mask] = len(d)
                break
    require(len(table) == 1 << len(holes), "missing a cost")
    return table


def prices():
    holes = [(40, 30), (40, 32), (38, 33), (38, 35), (39, 35)]
    table = restoration_table(140, [(39, 31), (41, 31), (38, 34), (39, 34), (38, 36)], holes)
    for mask, cost in table.items():
        k = mask.bit_count()
        best = [0, 2, 3, 4, 5, 5][k]
        if k == 1:
            best += mask in (2, 4)
        elif k == 2:
            best += mask not in (3, 24)
        elif k == 3:
            best += (mask & 3) not in (0, 3)
        require(cost == best, (mask, cost, best))
    sharp = [(23, 20), (25, 20), (22, 22), (23, 22), (24, 22)]
    first = restoration_table(120, [(24, 20), (23, 21), (24, 21)], sharp)
    require(first[1] == 3 and min(first[1 << i] for i in range(1, 5)) <= 2,
            "the earliest deletion is not cheapest")
    require(all(max(abs(x-23), abs(y-20)) == 2 and x+y > 43
                for x, y in sharp[1:]), "radius two")
    print("PASS: 32 W140 reversal prices; singleton prices 2,3,3,2,2; W120 radius two sharp.")


def verify():
    prices()
    five = board_check({(39, 31), (41, 31), (38, 34), (39, 34), (38, 36)},
                       {(40, 30), (40, 32), (38, 33), (38, 35), (39, 35)}, 3)
    two = board_check({(21, 33), (21, 35)}, {(20, 34), (22, 34)}, 0)
    require((five, two) == (31, 3), "cut census")
    print("PASS: W140 tight marked cut 5/5 (3 marked); tight unmarked pair 2/2; 34 cuts.")


def search(root):
    # Memoize unordered partial edits and locate overloads by intersections.
    # A safe partial edit with more holes than additions needs another peer.
    # With equal numbers it would NOT need one: this is the key distinction
    # from the strict reverse-Hall pruning used in cluster.py.
    seen = set()

    def visit(add, delete):
        if (add, delete) in seen:
            return
        seen.add((add, delete))
        for p in sorted(add):
            for c in sorted((window(p) & add) | (old(p) - delete)):
                options = old(c) - delete
                if len(options) + len(window(c) & add) > 5:
                    if len(delete) < 4:
                        for q in options:
                            visit(add, delete | {q})
                    return
        require(len(add) < len(delete), ("unresolved", add, delete))
        for p in frozenset.union(*(blanks(q) for q in delete)) - add:
            visit(add | {p}, delete)

    visit(frozenset({root}), frozenset())
    return len(seen)


def search_all():
    roots = [(30+t+max(d, 0), 30+t+max(-d, 0)) for d in range(-2, 8)
             for t in range(10) if marked((30+t+max(d, 0), 30+t+max(-d, 0)))]
    require(len(roots) == 33 and all(not template(*p) for p in roots), "root census")
    counts = [search(p) for p in roots]
    print(f"PASS: budget=4 roots={len(counts)} distinct_states={sum(counts)}"
          f" min={min(counts)} max={max(counts)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true", help="replay the local exclusion")
    args = parser.parse_args()
    verify()
    if args.search:
        search_all()
