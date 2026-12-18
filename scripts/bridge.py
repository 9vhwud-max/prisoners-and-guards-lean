"""V9 physical-square check of the two interface bounds; stdlib only.

python scripts/bridge.py 240 --family edge
python scripts/bridge.py 128 --file board.txt --witness
Only the price uses a bounded collar. The audit and exact defect use the
whole input, without any assumption of optimality or of periodicity.
"""
import argparse
import json
from pathlib import Path

from compensation import example
from hall import adjacent, certificate, maximum, neighbours
from regular_patch import edits, install, regular
from structure import require
from surplus import audit
from wing import EXCEPTIONS


def measure(board, witness=False):
    n = len(board)
    require(n >= 20 and all(len(row) == n and set(row) <= {0, 1} for row in board),
            "need a binary square of order at least 20")
    ref = example(n, "repaired")
    score, baseline = audit(board), audit(ref)
    plus, holes = edits(board, ref)
    request = {p for p in plus if regular(n, p)}

    def delta(p):
        x, y = p
        return min(x, n-1-x)-min(y, n-1-y)

    def marked(p):
        x, y = p
        phase = 5 if n % 2 == 0 and ((2*x >= n) != (2*y >= n)) else 0
        t = (min(x, n-1-x, y, n-1-y)+phase) % 10
        d = delta(p)
        return -2 <= d <= 7 and (EXCEPTIONS[d+2] >> t) & 1

    middle = {p for p in request if 4 <= abs(delta(p)) <= 8}
    flank = {p for p in holes if 2 <= abs(delta(p)) <= 10}
    ribbon = maximum(middle, flank)
    require(len(ribbon[0]) == len(middle), "interface Hall")
    exceptional = {p for p in request if marked(p)}
    require(len(maximum(request-exceptional, holes)[0]) == len(request-exceptional),
            "wing matching")
    core = {p for p in request if -2 <= delta(p) <= 3}
    belt = {p for p in request if 4 <= delta(p) <= 8}
    outer = {p for p in request if 9 <= delta(p) <= 14}
    shared = neighbours(belt, holes) & neighbours(outer, holes)
    require(all(5 <= delta(q) <= 10 for q in shared), "bridge geometry")
    price = min(len(exceptional), len(core)+len(shared))
    sol = maximum(request, holes)
    pairs, selected, _ = sol
    debt = len(request)-len(pairs)
    require(debt <= price, "local certificate")
    exterior = sum(abs(delta(p)) > 17 for p in plus)
    require(max(0, score-baseline-debt-10920)**2 <= 9984*exterior, "integrated bound")
    result = dict(n=n, P=score, reference=baseline, regular=len(request),
                  interface=len(middle), interfaceMatched=len(ribbon[0]),
                  exception=len(exceptional), core=len(core), bridges=len(shared),
                  price=price, debt=debt, exterior=exterior)
    if debt:
        # Shrink a deficient set by testing the matching condition after
        # deleting one vertex. A retained vertex remains essential on subsets.
        q = selected.copy()
        for p in sorted(selected):
            if p in q and len(maximum(q-{p}, holes)[0]) < len(q)-1:
                q.remove(p)
        bad = neighbours(q, holes)
        require(len(q) == len(bad)+1 and all(len(adjacent(p, q)) >= 2 for p in bad),
                "not a unit circuit")
        require(q & exceptional and any(5 <= abs(delta(p)) <= 8 for p in q | bad),
                "no compulsory type or rim hit")
        require(q & core or (neighbours(q & belt, holes) & neighbours(q & outer, holes)),
                "no core or bridge")
        require(audit(install(ref, q, bad)) == baseline+1, "unit splice")
        result.update(unitAdd=sorted(q), unitRemove=sorted(bad))
    if witness:
        result.update(regularCut=certificate(request, sol),
                      interfacePairs=certificate(middle, ribbon),
                      marked=sorted(exceptional), jointHoles=sorted(shared))
    return result


def verify():
    for n in (20, 80, 113, 160, 161):
        for family in ("seam", "edge", "repaired"):
            r = measure(example(n, family))
            require(r["debt"] == 0, r)
    measure(example(120, "ribbons"))
    for n in (100, 101):
        # A sparse legal stress case that uses both orientations.
        measure([[(x+y) % 2 for x in range(n)] for y in range(n)])
    print("PASS: V9 restricted interface matching, phase masks, bridges and integrated area.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    source = cli.add_mutually_exclusive_group()
    source.add_argument("--file", type=Path)
    source.add_argument("--family", choices=("edge", "seam", "repaired", "ribbons"), default="edge")
    cli.add_argument("--witness", action="store_true")
    args = cli.parse_args()
    require(args.n >= 20, "order below 20")
    if args.file:
        rows = args.file.read_text(encoding="utf8").splitlines()
        require(len(rows) == args.n, "height mismatch")
        a = [[".0#1".index(c)//2 for c in row] for row in rows]
    else:
        a = example(args.n, args.family)
    print(json.dumps(measure(a, args.witness), sort_keys=True))
