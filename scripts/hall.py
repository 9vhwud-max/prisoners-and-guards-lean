"""V8 Hall certificates on cylinders and ordinary squares (standard library).

python scripts/hall.py 80 --family edge --radius 8 --profile
python scripts/hall.py 80 --file board.txt --flip 1 --witness

Coordinates are (depth, column) in each arm and (column, row) on a
square. Deficient sets refer to the first shore. The scores bestP and
bestRef optimize only radius-two cover splices, not arbitrary boards.
"""
import argparse
from collections import deque
import json
from pathlib import Path

import compensation
from structure import require
from surplus import audit
from wedge import target


def adjacent(point, right):
    a, b = point
    return [(i, j) for i in range(a-2, a+3) for j in range(b-2, b+3)
            if (i, j) in right]


def neighbours(left, right):
    return {y for x in left for y in adjacent(x, right)}


def maximum(left, right, initial=None, *, graph=None):
    """Iterative Hopcroft-Karp. Return a matching, a maximizing U and N(U).

    Alternating reachability from the free left sites gives U. The
    equality |U|-|N(U)| = |left|-|matching| independently certifies both
    optima: no matching can cover more than |left|-|U|+|N(U)| sites.
    """
    edges = {x: adjacent(x, right) if graph is None else
             [y for y in graph[x] if y in right] for x in sorted(left)}
    pair = dict(initial or {})
    owner = {y: x for x, y in pair.items()}
    require(len(owner) == len(pair) and all(y in edges.get(x, ()) for x, y in pair.items()),
            "invalid initial matching")
    while True:
        roots = [x for x in edges if x not in pair]
        depth = dict.fromkeys(roots, 0)
        queue = deque(roots)
        shortest = None
        while queue:
            x = queue.popleft()
            if shortest is not None and depth[x] >= shortest:
                break
            for y in edges[x]:
                z = owner.get(y)
                if z is None:
                    shortest = depth[x] + 1
                elif z not in depth:
                    depth[z] = depth[x] + 1
                    queue.append(z)
        if shortest is None:
            break

        # Explicit stack: no recursion even on very long alternating paths.
        choices = {x: iter(edges[x]) for x in depth}
        before = len(pair)
        for root in roots:
            stack = [root]
            while stack:
                x = stack[-1]
                for y in choices[x]:
                    z = owner.get(y)
                    if z is None:
                        if depth[x]+1 != shortest:
                            continue
                        while stack:
                            u = stack.pop()
                            old = pair.get(u)
                            pair[u], owner[y] = y, u
                            y = old
                            del depth[u]
                        break
                    if depth.get(z) == depth[x]+1 < shortest:
                        stack.append(z)
                        break
                else:
                    del depth[stack.pop()]
        require(len(pair) > before, "no augmentation on shortest level")

    chosen = set(depth)
    near = {y for x in chosen for y in edges[x]}
    require(set(pair) <= left and len(set(pair.values())) == len(pair) and
            all(y in edges[x] for x, y in pair.items()), "not an injection")
    require(len(chosen)-len(near) == len(left)-len(pair), "non-tight Hall cut")
    return pair, chosen, near


def certificate(left, solution):
    pair, chosen, near = solution
    return dict(pairs=sorted(pair.items()), unmatched=sorted(left-pair.keys()),
                selected=sorted(chosen), neighbours=sorted(near))


def priorities(n, holes, surplus):
    """Admit one diagonal shell at a time, preserving all earlier matched sites.

    Each stage checks a tight dual cut. The final injection is tested
    against the entire sequence of certified minima.
    """
    layers = [set() for _ in range((n+1)//2)]
    for t, x in holes:
        layers[min(x, n-1-x)-t].add((t, x))
    active, curve = set(), []
    solution = ({}, set(), set())
    for layer in layers:
        if layer:
            active.update(layer)
            solution = maximum(active, surplus, solution[0])
        curve.append(len(active)-len(solution[0]))
    missed = 0
    for layer, optimum in zip(layers, curve):
        missed += len(layer-solution[0].keys())
        require(missed == optimum, "nonoptimal shell in priority assignment")
    return solution, curve


def arm(rows, phase, radius, witness, profile):
    n = len(rows)
    height = 5*((n-20)//10)
    holes, surplus, local = set(), set(), set()
    for t in range(height):
        for x in range(t+5, n-5-t):
            d = min(x, n-1-x)-t
            ref = target(t, x, phase)
            value = min(ref, rows[t][x]) if d <= 8 else rows[t][x]
            if t+1 == height:
                value = 0
            if value < ref:
                holes.add((t, x))
                if d <= radius:
                    local.add((t, x))
            if value > ref:
                surplus.add((t, x))

    restricted = maximum(local, surplus)
    if profile:
        full, curve = priorities(n, holes, surplus)
    else:
        full = maximum(holes, surplus, restricted[0])
    c = compensation.arm(rows, phase, radius)[6]
    matched, local_matched = len(full[0]), len(restricted[0])
    dr = len(local)-local_matched
    require(matched == len(surplus) and len(holes)-matched == c, "full Hall deficit")
    restriction = {x: full[0][x] for x in local if x in full[0]}
    require(0 <= dr <= c and len(restriction) == local_matched, "local Hall deficit")
    result = dict(holes=len(holes), surplus=len(surplus), C=c, matched=matched,
                  localHoles=len(local), localMatched=local_matched, Dr=dr)
    if profile:
        require(curve[min(radius, len(curve)-1)] == dr and curve[-1] == c, "profile endpoints")
        result["DrProfile"] = curve
    if witness:
        result.update(full=certificate(holes, full),
                      local=certificate(local, (restriction, restricted[1], restricted[2])))
    return result


def gap(n, x, y):
    return abs(min(x, n-1-x)-min(y, n-1-y))


def splice(board, score, selected, near):
    out = [list(row) for row in board]
    for x, y in selected:
        require(out[y][x] == 0, "selected occupied cell")
        out[y][x] = 1
    for x, y in near:
        require(out[y][x] == 1, "removed empty cell")
        out[y][x] = 0
    value = audit(out)
    require(value == score+len(selected)-len(near), "splice score")
    return value


def square(a, radius, witness):
    n = len(a)
    b = compensation.example(n, "repaired")
    score, ref = audit(a), audit(b)
    e = {(x, y) for y in range(n) for x in range(n) if a[y][x] > b[y][x]}
    h = {(x, y) for y in range(n) for x in range(n) if a[y][x] < b[y][x]}
    require(score+len(h) == ref+len(e), "square discrepancy")
    eh, he = maximum(e, h), maximum(h, e)
    matched = len(eh[0])
    require(matched == len(he[0]), "square matching sizes")
    band_e = {p for p in e if gap(n, *p) <= radius}
    band_h = {p for p in h if gap(n, *p) <= radius}
    near_h, near_e = neighbours(band_e, h), neighbours(band_h, e)
    result = dict(E=len(e), H=len(h), matched=matched,
                  lossE=len(e)-matched, lossH=len(h)-matched, ref=ref,
                  bandE=len(band_e), bandH=len(band_h), nearH=len(near_h), nearE=len(near_e),
                  spliceRef=splice(b, ref, band_e, near_h),
                  spliceP=splice(a, score, band_h, near_e),
                  bestRef=splice(b, ref, eh[1], eh[2]), bestP=splice(a, score, he[1], he[2]))
    require(result["bestRef"] == result["bestP"] >= max(result["spliceRef"], result["spliceP"]),
            "optimal square cover splice")
    if witness:
        result.update(EtoH=certificate(e, eh), HtoE=certificate(h, he))
    return result


def measure(a, flip=0, radius=8, witness=False, profile=False):
    """Extend the V7 ledger with full and local Hall cuts and square splices."""
    r = compensation.measure(a, flip, radius)
    n = len(a)
    arms = []
    for vertical in (False, True):
        rows = list(zip(*a)) if vertical else a
        for high in (False, True):
            phase = int(high and n % 2 == 0) ^ (flip >> len(arms) & 1)
            arms.append(arm(rows[::-1] if high else rows, phase, radius, witness, profile))
    if profile:
        r["DrProfile"] = list(map(sum, zip(*(side["DrProfile"] for side in arms))))
    dr = sum(side["Dr"] for side in arms)
    rh = max(0, r["Hplus"]+2*r["X"]-r["Hminus"]-2*dr)
    require(sum(side["C"] for side in arms) == r["C"], "full credit")
    require(max(0, r["cut"]) <= dr <= r["C"] and r["R"] <= rh <= r["cutDebt"], "Hall debt")
    if radius >= 8:
        require(r["M"]-r["Y"] <= dr and rh <= r["local"], "shoulder rebate")
    r.update(flip=flip, radius=radius, Dr=dr, RH=rh, arms=arms,
             square=square(a, radius, witness))
    return r


def verify():
    # A proper maximizing subset: the isolated point contributes one
    # even though choosing all three points gives zero deficiency.
    left = {(0, 0), (3, 0), (10, 0)}
    right = {(1, 0), (2, 0), (4, 0)}
    pair, chosen, near = maximum(left, right)
    require(len(pair) == 2 and chosen == {(10, 0)} and not near, "proper Hall cut")
    # A chain whose final augmentation needs more than 1000 left sites.
    k = 1100
    left = {(3*i, 0) for i in range(1, k+1)} | {(0, 2)}
    right = {(3*i+1, 0) for i in range(k)} | {(2, 4)}
    require(len(maximum(left, right)[0]) == k+1, "long chain")
    for n in (20, 40, 80, 100):
        for name in ("repaired", "seam", "edge"):
            r = measure(compensation.example(n, name))
            s = r["square"]
            require(s["lossE"] == s["lossH"] == 0 and s["bestP"] == r["P"], name)
            if name == "repaired":
                require(s["E"] == s["H"] == 0, name)
    a = compensation.example(80, "edge")
    narrow, wide = measure(a, 0, 4), measure(a, 0, 80, True)
    require(narrow["Dr"] == 0 and wide["Dr"] == wide["C"] and wide["RH"] == wide["R"],
            "radius endpoints")
    r = measure(compensation.example(60, "ribbons"), 15, 12, profile=True)
    require(r["DrProfile"][12] == r["Dr"] and r["DrProfile"][-1] == r["C"], "profile")
    measure(a, 15, 8, witness=True, profile=True)
    measure([[0]*41 for _ in range(41)], 1, 8)
    print("PASS: V8 maximum matchings, tight cuts, local Hall rebates and square splices.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--family", choices=("seam", "edge", "repaired", "ribbons"), default="seam")
    group.add_argument("--file", type=Path)
    cli.add_argument("--flip", type=int, default=0, help="four-bit constant phase changes")
    cli.add_argument("--radius", type=int, default=8, help="diagonal distance for both local tests")
    cli.add_argument("--witness", action="store_true", help="include matching pairs and optimal cuts")
    cli.add_argument("--profile", action="store_true", help="one optimum matching for every radius")
    args = cli.parse_args()
    require(args.n >= 20, "n must be at least 20")
    if args.file:
        rows = args.file.read_text(encoding="utf8").splitlines()
        require(len(rows) == args.n, "height mismatch")
        a = [[".0#1".index(cell)//2 for cell in row] for row in rows]
    else:
        a = compensation.example(args.n, args.family)
    print(json.dumps(measure(a, args.flip, args.radius, args.witness, args.profile), sort_keys=True))
