"""V10: active windows, bridge peeling, and independently rerouted sectors.

python scripts/drain.py 240 --family edge
python scripts/drain.py 128 --file board.txt --witness
Coordinates (column, row). A jam on trimmed edges alone is not a
counterexample. CP-SAT and compiled extensions are not required.
"""
import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from compensation import example
from hall import adjacent, maximum
from regular_patch import edits, regular
from structure import require
from surplus import audit


def active_graph(board, ref, left, right):
    n = len(board)
    graph = {p: set() for p in left}
    # All centres below are interior: every left vertex is regular.
    for x in range(1, n-1):
        for y in range(1, n-1):
            if not (ref[y][x] or board[y][x]):
                continue
            square = {(i, j) for i in range(x-1, x+2) for j in range(y-1, y+2)}
            new = square & left
            old = square & right
            if not new or not old:
                continue
            if sum(ref[b][a] or board[b][a] for a, b in square) <= 5:
                continue
            for p in new:
                if ref[y][x] or p == (x, y):
                    graph[p].update(old if board[y][x] else {(x, y)})
    for p, targets in graph.items():
        require(targets <= set(adjacent(p, right)), "nonlocal active edge")
    return {p: sorted(v) for p, v in graph.items()}


def peel(parts, holes, graph, witness=False):
    """At each round, reach all pivotal holes in three alternating searches."""
    def cuts(blocked):
        answers = []
        for left in parts:
            pair, seen, _ = maximum(left, holes-blocked, graph=graph)
            pivots = {q for x in seen for q in graph[x] if q in blocked}
            answers.append((len(left)-len(pair), pivots))
        return answers

    weight = Counter()
    init = {}
    clashes = 0
    for left in parts:
        pair, _, _ = maximum(left, holes, graph=graph)
        require(len(pair) == len(left), "sector not payable")
        weight.update({q for x in left for q in graph[x]})
        used = set(init.values())
        for p, q in pair.items():
            if q not in used:
                init[p] = q
            else:
                clashes += 1
    # With all holes initially blocked, exactly the shared holes survive.
    k = {q for q in weight if weight[q] >= 2}
    sizes = [len(k)]
    while True:
        current = cuts(k)
        hit = Counter(q for _, pivots in current for q in pivots)
        keep = {q for q in k if hit[q] >= 2}
        if k == keep:
            break
        k = keep
        sizes.append(len(k))

    left = set.union(*parts)
    matched, reached, _ = maximum(left, holes, init, graph=graph)
    d = len(left)-len(matched)
    costs = [a for a, _ in current]
    cap = sum(costs)-max(costs)
    require(d <= cap, "separator bound")
    # An attained maximum, recorded even when enumeration is too costly.
    w = Counter()
    for part in parts:
        w.update({q for x in part & reached for q in graph[x]})
    s = {q for q in w if w[q] >= 2}
    value = sum(a for a, _ in cuts(s))-len(s)
    require(value == d, "wrong attained bridge demand")
    require(set(init) <= set(matched), "lost a covered request")
    result = dict(links=sum(map(len, graph.values())), rounds=sizes, demand=costs,
                  cap=cap, deficit=d, initialMisses=clashes, repaired=clashes-d)
    if witness:
        result.update(kernel=sorted(k), paid=sorted(matched.items()), missed=sorted(left-set(matched)),
                      maximizingBlock=sorted(s), selected=sorted(reached))
    if len(k) <= 8 and len(left) < 500:
        best = max(sum(a for a, _ in cuts(set(t)))-len(t)
                   for i in range(len(k)+1) for t in combinations(k, i))
        require(best == d, "kernel maximum")
        result["checkedSubsets"] = 2**len(k)
    return result


def diagnostics(n, delta, left, a, b, holes, graph, debt):
    def phase(p):
        x, y = p
        shift = 5 if n % 2 == 0 and ((2*x >= n) != (2*y >= n)) else 0
        return (min(x, n-1-x, y, n-1-y)+shift) % 10

    def rare(q):
        return (delta(q), phase(q)) in {(9, 7), (10, 2)}

    east = {p for p in left if delta(p) >= 9}
    touched = {q for p in b for q in adjacent(p, holes)}
    parent = {}

    def find(p):
        parent.setdefault(p, p)
        while parent[p] != p:
            parent[p] = parent[parent[p]]
            p = parent[p]
        return p

    bridges = set()
    for p in east:
        for q in adjacent(p, holes):
            parent[find(q)] = find(p)
            if q in touched:
                bridges.add(q)
    ordinary = sorted(q for q in bridges if not rare(q))
    representatives = {find(q): q for q in ordinary}
    cost = sum(-2 <= delta(p) <= 3 for p in a)+len(ordinary)-len(representatives)
    require(debt <= cost, "component discount")
    free = {q for q in holes if 2 <= delta(q) <= 10 and not rare(q)}
    require(len(maximum(b, free, graph=graph)[0]) == len(b), "rare holes needed on belt")
    require(len(maximum(east, holes-set(representatives.values()))[0]) == len(east),
            "failed simultaneous reservations")

    from wing import EXCEPTIONS
    owners = {}
    for p in left:
        for q in graph[p]:
            owners.setdefault(q, set()).add(p)

    def hot(p):
        d = delta(p)
        if not (-2 <= d <= 7 and EXCEPTIONS[d+2] >> phase(p) & 1):
            return False
        x, y = p
        if sum((i, j) in holes for i in range(x-6, x+7) for j in range(y-6, y+7)) < 4:
            return False
        return any(len((owners.get(q, set()) | owners.get(r, set()))-{p}) >= 2
                   for q, r in combinations(adjacent(p, holes), 2))

    cold = {p for p in left if not hot(p)}
    require(len(maximum(cold, holes, graph=graph)[0]) == len(cold), "cold matching")
    return dict(bridges=len(bridges), ordinary=len(ordinary), components=len(representatives),
                componentPrice=cost, hot=len(left-cold))


def sharp(q):
    """BankExample.lean: the right pair must take q on an ordinary 128-square."""
    ref = example(128, "repaired")
    x, y = q
    pair = {(x-1, y-1), (x+1, y-1)}
    triple = pair | {(x-1, y+2)}
    board = [[int((i, j) in triple or
                  (ref[j][i] and (i, j) not in {q, (x, y-2)} and bool(adjacent((i, j), pair))))
              for i in range(128)] for j in range(128)]
    left, holes = edits(board, ref)
    require(left == triple and len(maximum(pair, holes-{q})[0]) == 1, "bridge not forced")
    return board


def measure(board, witness=False):
    n = len(board)
    require(n >= 20 and all(len(r) == n and set(r) <= {0, 1} for r in board), "bad square")
    ref = example(n, "repaired")
    score, base = audit(board), audit(ref)
    plus, holes = edits(board, ref)
    left = {p for p in plus if regular(n, p)}

    def delta(p):
        x, y = p
        return min(x, n-1-x)-min(y, n-1-y)

    a = {p for p in left if -3 <= delta(p) <= 3}
    b = {p for p in left if 4 <= delta(p) <= 8}
    c = left-a-b
    graph = active_graph(board, ref, left, holes)
    trimmed = {p: [q for q in graph[p] if (p not in a or -4 <= delta(q) <= 5)
                   and (p not in b or 2 <= delta(q) <= 10)] for p in left}
    exact = peel((a, b, c), holes, graph, witness)
    cut = peel((a, b, c), holes, trimmed, witness)
    debt = len(left)-len(maximum(left, holes)[0])
    require(debt <= exact["deficit"] <= cut["deficit"], "wrong inclusion order")
    return dict(n=n, population=score, reference=base, parts=[len(a), len(b), len(c)],
                debt=debt, active=exact, trimmed=cut,
                **diagnostics(n, delta, left, a, b, holes, graph, debt))


def verify():
    for n, fam in ((100, "seam"), (121, "edge"), (120, "ribbons"), (80, "repaired")):
        result = measure(example(n, fam))
        require(result["active"]["deficit"] == 0, "unexpected active witness")
    for q in ((26, 17), (32, 22)):
        r = measure(sharp(q))
        require((r["bridges"], r["ordinary"], r["debt"]) == (1, 0, 0), r)
    # A synthetic three-way collision: each sector alone can pay,
    # but the whole graph really does have deficit two.
    test = peel(({1}, {2}, {3}), {4}, {1: [4], 2: [4], 3: [4]})
    require(test["deficit"] == test["cap"] == 2 and test["rounds"] == [1], test)
    print("PASS: V10 active sectors, alternating repair and pivotal bridge kernels.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    source = cli.add_mutually_exclusive_group()
    source.add_argument("--file", type=Path)
    source.add_argument("--family", choices=("edge", "seam", "repaired", "ribbons"), default="edge")
    cli.add_argument("--witness", action="store_true")
    args = cli.parse_args()
    if args.file:
        rows = args.file.read_text(encoding="utf8").splitlines()
        require(len(rows) == args.n, "height mismatch")
        a = [[".0#1".index(c)//2 for c in row] for row in rows]
    else:
        a = example(args.n, args.family)
    print(json.dumps(measure(a, args.witness), sort_keys=True))
