"""Occupancy atoms and paired implication tests (stdlib only).

Run without arguments for the two unavoidable-hole example in ForkExample.
For a square, e.g. python scripts/fork_check.py 160 --family ribbons, split
the regular additions at a signed offset, ignoring other additions. A failed
projection is *not* a Hall counterexample. Only the Lean theorems are proofs.
"""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from drain import active_graph, audit, edits, example, maximum, regular, require


def locked():
    a = example(120, "repaired")
    for x, y in ((24, 16), (26, 16)):
        a[y][x] = 1
    for x, y in ((22, 14), (25, 15), (27, 15), (22, 17), (25, 17), (27, 17)):
        a[y][x] = 0
    return a


def box(n, p):
    x, y = p
    return {(i, j) for i in range(max(0, x-1), min(n, x+2))
            for j in range(max(0, y-1), min(n, y+2))}


def atoms(n, base, pool):
    """All centre-specific inclusion-minimal overfull subsets of pool."""
    out = set()
    for z in {z for p in pool for z in box(n, p)}:
        if z not in base and z not in pool:
            continue
        w = box(n, z) - {z}
        k = max(0, len(w)//2 + 1 - len(w & base))
        for c in combinations(sorted(w & pool), k):
            t = c if z in base else tuple(sorted((*c, z)))
            require(t, "base already overfull")
            out.add((z, t))
    return sorted(out)


def scc(pool, clauses):
    """Kosaraju in source-first component order. No recursion depth limit."""
    graph = {(p, i): [] for p in sorted(pool) for i in (0, 1)}
    rev = {s: [] for s in graph}
    for i, x, y in clauses:
        for p, q in ((x, y), (y, x)):
            graph[p, i].append((q, 1-i))
            rev[q, 1-i].append((p, i))
    seen, order = set(), []
    for u in graph:
        todo = [(u, False)]
        while todo:
            v, end = todo.pop()
            if end:
                order.append(v)
            elif v not in seen:
                seen.add(v)
                todo.append((v, True))
                todo.extend((w, False) for w in graph[v])
    comp = {}
    for i, u in enumerate(reversed(order)):
        todo = [u]
        while todo:
            v = todo.pop()
            if v not in comp:
                comp[v] = i
                todo.extend(rev[v])
    both = {q for q in pool if comp[q, 0] == comp[q, 1]}
    paints = {q: int(comp[q, 1] > comp[q, 0]) for q in pool}
    if not both:
        require(not any(paints[x] == paints[y] == i for i, x, y in clauses),
                "invalid projection colouring")
    return both, paints


def check(f, boundary=8, detail=False):
    n = len(f)
    require(n >= 20 and all(len(r) == n and set(r) <= {0, 1} for r in f), "bad square")
    ref = example(n, "repaired")
    score, origin = audit(f), audit(ref)
    a, holes = edits(f, ref)
    left = {p for p in a if regular(n, p)}
    board = [row[:] for row in f]
    for x, y in a-left:
        board[y][x] = 0
    graph = active_graph(board, ref, left, holes)

    def side(p):
        x, y = p
        return int(min(x, n-1-x)-min(y, n-1-y) > boundary)

    def render(b):
        return [[int((x, y) in b) for x in range(n)] for y in range(n)]

    w = {(x, y) for y, row in enumerate(ref) for x, b in enumerate(row) if b}
    hit = [{q for p in left if side(p) == i for q in graph[p]} for i in (0, 1)]
    pool = hit[0] & hit[1]
    base = [(w-hit[i]) | {p for p in left if side(p) == i} for i in (0, 1)]
    for b in base:
        audit(render(b))
    rules = [(i, z, t) for i in (0, 1) for z, t in atoms(n, base[i], pool)]
    # Retain the lexicographically first pair, or a singleton loop.
    pairs = sorted({(i, t[0], t[min(len(t)-1, 1)]) for i, z, t in rules})
    both, paint = scc(pool, pairs)
    # Charging all contradictory variables is sufficient, not always cheapest.
    healthy = pool-both
    clean, paint = scc(healthy, [(i, x, y) for i, x, y in pairs if x in healthy and y in healthy])
    require(not clean, "restriction created a cycle")
    after = [b | {q for q in healthy if paint[q] == i} for i, b in enumerate(base)]
    gaps = []
    for b in after:
        a = render(b)
        audit(a)
        new, old = edits(a, ref)
        gaps.append(len(new)-len(maximum(new, old)[0]))
    require(w-(after[0] | after[1]) == both, "wrong overlap cost")
    gap = len(left)-len(maximum(left, holes)[0])
    require(gap <= len(both)+sum(gaps), "bad defect bound")
    data = dict(n=n, population=score, reference=origin, regular=len(left),
                shared=len(pool), atomSizes=dict(Counter(len(t) for _, _, t in rules)),
                pairs=len(pairs), charged=len(both), children=gaps, defect=gap)
    if detail:
        data.update(atoms=rules, paid=sorted(both), graph=sorted(graph.items()))
    return data


def verify():
    a = check(locked(), detail=True)
    shared = [(25, 15), (25, 17)]
    require(a["regular"] == a["shared"] == a["charged"] == 2 and a["defect"] == 0, a)
    require(a["paid"] == shared, a)
    require(all((i, q, (q,)) in a["atoms"] for q in shared for i in (0, 1)), a)
    # A synthetic pair of odd walks with no singleton loop.
    pool = {1, 2, 3}
    require(scc(pool, [(i, x, y) for i in (0, 1)
                       for x, y in combinations(pool, 2)])[0] == pool, "odd triangle")
    print("PASS: V11 locked pair at order 120; both releases fail but Hall deficit is zero.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", nargs="?", type=int)
    src = cli.add_mutually_exclusive_group()
    src.add_argument("--family", choices=("edge", "seam", "repaired", "ribbons"))
    src.add_argument("--file", type=Path)
    cli.add_argument("--boundary", type=int, default=8)
    cli.add_argument("--detail", action="store_true")
    args = cli.parse_args()
    if args.file:
        rows = args.file.read_text(encoding="utf8").splitlines()
        require(args.n in (None, len(rows)), "height mismatch")
        f = [[".0#1".index(c)//2 for c in row] for row in rows]
    elif args.n is not None:
        f = example(args.n, args.family or "edge")
    else:
        require(not args.family, "supply n for a family")
        verify()
        f = locked()
    print(json.dumps(check(f, args.boundary, args.detail), sort_keys=True))
