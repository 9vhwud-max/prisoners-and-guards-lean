#!/usr/bin/env python3
"""Exact multilayer folding of one active cut (Python 3.10+, stdlib).

  python scripts/layer.py
  python scripts/layer.py --example chain --fractional --pooled --free-pooled
  python scripts/layer.py --example twist --fractional --free-pooled
  python scripts/layer.py --example marked --layers 2 --fractional
  python scripts/layer.py --file board.txt --subset-file points.json

Board/subset syntax is that of fold_loss.py. Requests must all be used.
Within each layer, phases are sets; deletions across layers must respect
each phase's input multiplicity. Unused deletion copies are allowed.
--layers compares the *minimum* layer count with a bound. --pooled also
computes minimum total deletion uses if only the support, not the
multiplicities, is fixed (with no bound on layers). --free-pooled instead
allows arbitrary occupied template phases, still paying once per use.
--fractional adds exact rational LPs, not a floating-point heuristic.
Fractions are strings.
All phase lists are [packed x-y, packed y modulo 10]. Limits raise an
error, never a conclusion of infeasibility. No conclusion about Hall
failure or other active cuts follows from infeasible layers.
"""
import argparse
import json
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path

from fold_loss import (CASES, key, load_board, overloads, pack, prune, require,
                       sample, subset, template, window)

CHAIN = [(18, 16), (21, 18), (23, 21), (26, 24)]
LINKS = [(19, 16), (22, 19), (24, 22)]
HOLES = set(LINKS) | {(17, 17), (20, 19), (25, 25), (22, 22), (27, 23), (22, 18)}
WINDING = [(29, 27), (31, 28), (34, 31), (36, 32), (38, 34), (39, 37)]
WINDING_HOLES = {(30, 27), (29, 28), (32, 28), (32, 29), (35, 31), (34, 32),
                 (37, 33), (39, 35), (39, 38)}
TWIST_HOLES = {(30, 27), (28, 28), (30, 28), (32, 29), (35, 31), (34, 32),
               (37, 33), (38, 35), (39, 38)}
EXAMPLES = {"chain": (120, CHAIN, HOLES), "winding": (140, WINDING, WINDING_HOLES),
            "twist": (140, WINDING, TWIST_HOLES)}
MAX_PHASES = 14
MAX_HOLES = 128
MAX_REQUESTS = 180
MAX_PATTERNS = 65536
MAX_LP_CELLS = 120000
DEFAULT_LIMIT = 1000000


def board_example(name, size=None):
    if name not in EXAMPLES:
        return sample(name, size)
    side, add, delete = EXAMPLES[name]
    require(size in (None, side), f"{name} requires side {side}")
    b = sample("repaired", side)
    for x, y in set(add) | delete:
        b[y][x] ^= 1
    return b


def bits(mask):
    while mask:
        flag = mask & -mask
        yield flag.bit_length()-1
        mask ^= flag


def indices(mask, labels):
    return [labels[i] for i in bits(mask)]


def catalogue(reps, erased, tick, pooled_support=None):
    """All nonempty addition sets with all inclusion-minimal legal erasures.

    At every affected centre, either erase the old centre (if available)
    or pay for the closed-window excess in that window. A new centre is
    checked iff selected. Removing more old cells never spoils legality.
    Every feasible deletion set extends at least one branch at each step.
    If pooled_support is supplied, the only constraint across sheets is
    the total spend. Keep just one cheapest deletion set per addition set,
    preferring fewer new phases for *that sheet* to break ties.
    """
    add = {k: 1 << i for i, k in enumerate(reps)}
    holes = {k: 1 << j for j, k in enumerate(erased)}
    if pooled_support is not None:
        fresh = sum(v for k, v in holes.items() if k not in pooled_support)
    centres = {key(z): z for p in reps.values() for z in window(p)}
    rules = []
    for phase, z in sorted(centres.items()):
        if not template(*z) and phase not in add:
            continue
        cells = window(z)
        old = sum(template(*p) for p in cells)
        a = sum(add.get(key(p), 0) for p in cells)
        h = sum(holes.get(key(p), 0) for p in cells)
        rules.append((add.get(phase, 0), holes.get(phase, 0), old, a, h))

    def minimal(chosen):
        checks = []
        for new, centre, old, on, off in rules:
            if new and not chosen & new:
                continue
            excess = old + (on & chosen).bit_count() - 5
            if excess > 0:
                checks.append((centre, off, excess))
        checks.sort(key=lambda rule: rule[1].bit_count()-rule[2])
        seen = set()
        answers = set()
        best = None

        def visit(paid):
            nonlocal best
            tick()
            if paid in seen:
                return
            seen.add(paid)
            if pooled_support is not None:
                price = (paid.bit_count(), (paid & fresh).bit_count(), paid)
                if best is not None and price >= best:
                    return
            else:
                tick(len(answers))
                if any(x & paid == x for x in answers):
                    return
            todo = []
            for centre, off, excess in checks:
                need = excess - (paid & off).bit_count()
                if need <= 0 or paid & centre:
                    continue
                choices = off & ~(paid | centre)
                todo.append((comb(choices.bit_count(), need) + bool(centre),
                             centre, choices, need))
            if todo:
                todo.sort()
                # Disjoint still-unpaid windows demand separate coins.
                if pooled_support is not None and best is not None:
                    used, lower = 0, 0
                    for _, centre, choices, need in todo:
                        if not (centre | choices) & used:
                            used |= centre | choices
                            lower += 1 if centre else need
                    if (price[0]+lower, price[1]) > best[:2]:
                        return
                _, centre, choices, need = todo[0]
                if centre:
                    visit(paid | centre)
                for choice in combinations(bits(choices), need):
                    visit(paid | sum(1 << i for i in choice))
                return
            if pooled_support is not None:
                best = price
            else:
                answers.difference_update([x for x in answers if x & paid == paid])
                answers.add(paid)

        visit(0)
        if pooled_support is not None:
            return set() if best is None else {best[-1]}
        return answers

    pairs = []
    for chosen in range(1, 1 << len(add)):
        pairs.extend((chosen, paid) for paid in minimal(chosen))
        require(len(pairs) <= MAX_PATTERNS, f"more than {MAX_PATTERNS} layer patterns")
    return sorted(pairs, key=lambda t: (-t[0].bit_count(), t[1].bit_count(), *t))


def subtract(counts, picked):
    return tuple(c-((picked >> i) & 1) for i, c in enumerate(counts))


def integral(demand, budget, pairs, tick, pooled=False):
    """Exact cover DP. Permute a cover so one largest demand is served first."""
    incident = [[] for _ in demand]
    for a, h in pairs:
        for i in bits(a):
            incident[i].append((a, h))

    @cache
    def solve(left, capacity, k):
        tick()
        if not any(left):
            return 0, ()
        m = max(left)
        if m > k:
            return None
        pivot = left.index(m)
        forced = sum(1 << i for i, c in enumerate(left) if c == k)
        active = sum(1 << i for i, c in enumerate(left) if c)
        funds = sum(1 << j for j, c in enumerate(capacity) if c)
        best = None
        for a, h in incident[pivot]:
            tick()
            if a & ~active or forced & ~a or (not pooled and h & ~funds):
                continue
            nxt = subtract(left, a)
            rest = solve(nxt, () if pooled else subtract(capacity, h), min(k-1, sum(nxt)))
            if rest is not None:
                cost = rest[0] + h.bit_count()
                if not pooled:
                    return cost, ((a, h),) + rest[1]
                if best is None or cost < best[0]:
                    best = cost, ((a, h),) + rest[1]
        return best

    if pooled:
        return solve(demand, (), sum(demand))
    for layers in range(max(demand, default=0), sum(demand)+1):
        cover = solve(demand, budget, layers)
        if cover is not None:
            return cover
    return None


def fractional(demand, budget, pairs, tick, pooled=False):
    """Rational simplex on the dual, starting at zero, Bland's pivot rule.

    Maximise demand.u - budget.v over nonnegative prices subject to
    u(A) - v(H) <= 1 per legal layer. In the pooled variant v=0 and the
    right side is |H|. Nonminimal H are redundant in both problems.
    An unbounded ray certifies infeasibility. Otherwise extract tight
    primal and dual witnesses. Cover inequalities >= can be trimmed to
    equalities by splitting weighted layers and dropping surplus additions.
    """
    na = len(demand)
    obj = demand + (() if pooled else tuple(-b for b in budget))
    width = len(obj)
    require(len(pairs)*(width+1) <= MAX_LP_CELLS,
            f"fractional tableau exceeds {MAX_LP_CELLS} entries")
    nonbasic = list(range(width))
    basic = list(range(width, width+len(pairs)))
    rows = []
    for a, h in pairs:
        row = [(a >> i) & 1 for i in range(na)]
        if not pooled:
            row.extend(-((h >> j) & 1) for j in range(len(budget)))
        rows.append(row + [h.bit_count() if pooled else 1])
    gain = list(obj) + [0]

    def price(values, slope):
        u, v = values[:na], values[na:]
        require(all(x >= 0 for x in values), "negative dual price")
        for a, h in pairs:
            net = sum(indices(a, u)) - (0 if pooled else sum(indices(h, v)))
            require(net <= (0 if slope else h.bit_count() if pooled else 1), "dual violation")
        return sum(c*x for c, x in zip(obj, values))

    for _ in range(2000):
        tick()
        enter = [j for j in range(width) if gain[j] > 0]
        if not enter:
            values = [0]*(width+len(pairs))
            for i, b in enumerate(basic):
                if b < width:
                    values[b] = rows[i][-1]
            for j, b in enumerate(nonbasic):
                if b >= width:
                    values[b] = -gain[j]
            prices = values[:width]
            weights = values[width:]
            require(price(prices, False) == -gain[-1], "wrong dual value")
            return -gain[-1], prices, [(a, h, w) for (a, h), w in zip(pairs, weights) if w]
        j = min(enter, key=nonbasic.__getitem__)
        leave = [(Fraction(row[-1], row[j]), basic[i], i)
                 for i, row in enumerate(rows) if row[j] > 0]
        if not leave:
            direction = [0]*(width+len(pairs))
            direction[nonbasic[j]] = 1
            for i, b in enumerate(basic):
                direction[b] = -rows[i][j]
            prices = direction[:width]
            require(price(prices, True) > 0, "bad separating ray")
            return None, prices, []
        i = min(leave)[2]
        basic[i], nonbasic[j] = nonbasic[j], basic[i]
        pivot = rows[i]
        scale = Fraction(1, pivot[j])
        pivot[j] = 1
        pivot[:] = [x*scale for x in pivot]
        nz = [c for c, x in enumerate(pivot) if x]
        for row in rows + [gain]:
            if row is pivot or not row[j]:
                continue
            tick(len(nz))
            factor, row[j] = row[j], 0
            for c in nz:
                row[c] -= factor*pivot[c]
    raise ValueError("fractional pivot limit exceeded")


def analyze(board, selected=None, limit=DEFAULT_LIMIT, lp=False, pooled=False, layers=None,
            free_pooled=False):
    used = 0

    def tick(amount=1):
        nonlocal used
        used += amount
        require(used <= limit, f"search work cap {limit} exceeded; no optimum claimed")

    n = len(board)
    q, h = prune(board, selected)
    require(len(q) <= MAX_REQUESTS, f"more than {MAX_REQUESTS} requests")

    def grouped(points, old):
        groups = {}
        for p in sorted(points):
            x = pack(n, p)
            require(template(*x) == old, "wrong template bit")
            groups.setdefault(key(x), []).append(p)
        return dict(sorted(groups.items()))

    adds, holes = grouped(q, 0), grouped(h, 1)
    require(len(adds) <= MAX_PHASES, f"more than {MAX_PHASES} addition phases")
    require(len(holes) <= MAX_HOLES, f"more than {MAX_HOLES} deletion phases")
    demand = tuple(map(len, adds.values()))
    budget = tuple(map(len, holes.values()))
    alist, hlist = list(adds), list(holes)
    reps = {k: pack(n, pts[0]) for k, pts in adds.items()}
    reps_h = {k: pack(n, pts[0]) for k, pts in holes.items()}
    pairs = catalogue(reps, hlist, tick)

    def witness(cover, available, relaxed=False, rational=False):
        labels = list(available)
        totals, spent = [0]*len(adds), [0]*len(labels)
        allocation = []
        for a, d, weight in cover:
            require(weight > 0, "nonpositive layer weight")
            on, off = indices(a, alist), indices(d, labels)
            # Recalculate periodic closed counts independently of the enumeration.
            require(not overloads({reps[k] for k in on}, {available[k] for k in off}),
                    "illegal periodic layer")
            row = dict(add_phases=on, delete_phases=off)
            if rational:
                row["weight"] = str(weight)
            else:
                row["requests"] = [adds[alist[i]][totals[i]] for i in bits(a)]
                if not relaxed:
                    row["holes"] = [holes[hlist[j]][spent[j]] for j in bits(d)]
            for i in bits(a):
                totals[i] += weight
            for j in bits(d):
                spent[j] += weight
            allocation.append(row)
        require(all((x >= y if rational else x == y) for x, y in zip(totals, demand)),
                "unserved request")
        require(relaxed or all(x <= y for x, y in zip(spent, budget)), "spent twice")
        return allocation, sum(spent)

    def solve(relaxed, patterns=pairs, available=reps_h):
        result = integral(demand, budget, patterns, tick, relaxed)
        value = allocation = None
        if result is not None:
            count, cover = result
            allocation, spent = witness([(a, d, 1) for a, d in cover], available, relaxed)
            require(spent == count, "deletion count")
            value = count if relaxed else len(cover)
        out = dict(minimum=value, allocation=allocation)
        bound = len(h) if relaxed else layers
        if bound is not None:
            out.update(bound=bound, within_bound=value is not None and value <= bound)
        if lp:
            optimum, prices, cover = fractional(demand, budget, patterns, tick, relaxed)
            dual = dict(request_prices=list(map(str, prices[:len(adds)])),
                        hole_prices=list(map(str, prices[len(adds):])))
            if optimum is not None:
                allocation, deletes = witness(cover, available, relaxed, True)
                cost = deletes if relaxed else sum(w for _, _, w in cover)
                require(optimum == cost and (value is None or optimum <= value),
                        "primal/dual/integer mismatch")
                dual.update(minimum=str(optimum), allocation=allocation)
            else:
                require(value is None, "LP contradicts integer solution")
                dual.update(minimum=None, separating_ray=True)
            if bound is not None:
                dual["within_bound"] = optimum is not None and optimum <= bound
            out["fractional"] = dual
        return out

    out = dict(status="exact", n=n, requests=len(q), active_holes=len(h),
               addition_phases=alist, demand=demand, deletion_phases=hlist, budget=budget,
               active_neighbours=sorted(h), legal_minimal_patterns=len(pairs),
               layers=solve(False))
    if pooled:
        out["pooled_deletion_uses"] = solve(True)
    if free_pooled:
        # A deletion beyond all radius-two windows cannot affect any
        # checked centre. No other deletion can be needed for legality.
        free = {key(z): z for p in reps.values() for c in window(p)
                for z in window(c) if template(*z)}
        require(len(free) <= MAX_HOLES, f"more than {MAX_HOLES} free deletion phases")
        free = dict(sorted(free.items()))
        free_pairs = catalogue(reps, free, tick, pooled_support=holes)
        free_result = solve(True, free_pairs, free)
        free_result["available_phases"] = list(free)
        out["free_pooled_deletion_uses"] = free_result
    out["work"] = used
    return out


def regression():
    for name in [*CASES, "sharp", "chain", "seam"]:
        out = analyze(board_example(name), lp=True, pooled=name == "chain",
                      free_pooled=name == "chain")
        result = out["layers"]
        target = None if name == "chain" else 3 if name == "seam" else 2
        require(result["minimum"] == target, name)
        fractional_min = result["fractional"]["minimum"]
        if name == "chain":
            pooled = out["pooled_deletion_uses"]
            require(out["requests"] == 4 and out["active_neighbours"] == sorted(HOLES)
                    and fractional_min is None and pooled["minimum"] == 10
                    and pooled["fractional"]["minimum"] == "10", "chain separating cut")
            free = out["free_pooled_deletion_uses"]
            require(free["minimum"] == 9 and free["fractional"]["minimum"] == "9"
                    and len(free["allocation"]) == 1, "chain phase exchange")
            swapped = (HOLES - {(17, 17)}) | {(27, 26)}
            require(not overloads(set(CHAIN), swapped), "one phase exchange")
        print(f"{name}: |Q|={out['requests']}, |N|={out['active_holes']}, "
              f"layers={target}, fractional={fractional_min}")
    require(analyze(board_example("small"), set(), lp=True)["layers"]["minimum"] == 0,
            "empty cut")
    print("PASS: chain infeasible even fractionally; pooled support requires 10 > 9.")
    print("PASS: free pooled optimum 9 by replacing one deletion phase.")
    for name in ("winding", "twist"):
        out = analyze(board_example(name), lp=True, free_pooled=True)
        free = out["free_pooled_deletion_uses"]
        holes = EXAMPLES[name][2]
        require(out["requests"] == 6 and out["active_neighbours"] == sorted(holes)
                and len(out["deletion_phases"]) == (8 if name == "winding" else 9)
                and out["layers"]["fractional"]["minimum"] is None
                and free["minimum"] == 10 and free["fractional"]["minimum"] == "10",
                f"{name} free pooled lower bound")
        print(f"PASS: {name}: free pooled optimum 10 > 9, even fractionally.")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--file", type=Path)
    source.add_argument("--example", choices=[*CASES, "sharp", *EXAMPLES, "repaired",
                                              "seam", "edge", "switches", "ribbons"])
    parser.add_argument("--size", type=int, help="side for generated board")
    cut = parser.add_mutually_exclusive_group()
    cut.add_argument("--subset")
    cut.add_argument("--subset-file", type=Path)
    parser.add_argument("--layers", type=int, help="test a layer count bound")
    parser.add_argument("--pooled", action="store_true")
    parser.add_argument("--free-pooled", action="store_true")
    parser.add_argument("--fractional", action="store_true")
    parser.add_argument("--limit", type=int, default=DEFAULT_LIMIT, help="work cap")
    args = parser.parse_args()
    try:
        require(1 <= args.limit <= 5000000, "limit must be in 1..5000000")
        require(args.layers is None or args.layers >= 0, "negative layer bound")
        if not args.file and not args.example:
            require(args.size is None and args.subset is None and not args.subset_file
                    and args.layers is None and not args.pooled and not args.fractional
                    and not args.free_pooled and args.limit == DEFAULT_LIMIT,
                    "specify --example or --file")
            regression()
            return
        if args.file:
            require(args.size is None, "--file already determines the board order")
            board = load_board(args.file)
        else:
            board = board_example(args.example, args.size)
        q = None
        if args.subset_file:
            require(args.subset_file.stat().st_size <= 1024*1024, "subset JSON too large")
            q = subset(args.subset_file.read_text(encoding="utf8"))
        elif args.subset is not None:
            q = subset(args.subset)
        print(json.dumps(analyze(board, q, args.limit, args.fractional, args.pooled,
                                 args.layers, args.free_pooled), sort_keys=True))
    except (AssertionError, OSError, ValueError, RecursionError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
