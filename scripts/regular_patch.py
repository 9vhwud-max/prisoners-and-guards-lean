"""Check regular Hall inequalities and transplant a finite edit.

python scripts/regular_patch.py 120 --family seam --copies 1
python scripts/regular_patch.py 128 --file board.txt --witness
A legal input with regularDefect > 0 would refute the one-fifth conjecture.
A zero only checks that input; it cannot certify universal stability.
"""
import argparse
import json
from math import isqrt
from pathlib import Path

import compensation
from hall import adjacent, certificate, gap, maximum, neighbours
from structure import count as reference_count, require
from surplus import audit
from wedge import switches


def regular(n, p):
    return all(12 <= min(x, n-1-x) and 2*min(x, n-1-x)+54 <= n for x in p)


def edits(a, w):
    n = len(w)
    plus, minus = set(), set()
    for y in range(n):
        for x in range(n):
            if a[y][x] != w[y][x]:
                (plus if a[y][x] else minus).add((x, y))
    return plus, minus


def install(w, add, remove):
    g = [row[:] for row in w]
    for points, value in ((add, 1), (remove, 0)):
        for x, y in points:
            require(g[y][x] == 1-value, "inconsistent edit")
            g[y][x] = value
    return g


def repeat(n, add, remove, k):
    """Physical quadrants, not a translation of the entire small board."""
    size = n+20*n*k
    w = compensation.example(size, "repaired")
    old = audit(w)
    for j in range(k):
        delta = 10*n*j

        def move(x):
            return x + (delta if 2*x < n else size-n-delta)

        def scatter(points):
            return {(move(x), move(y)) for x, y in points}

        w = install(w, scatter(add), scatter(remove))
    value = audit(w)
    require(value == old+k*(len(add)-len(remove)), "amplification")
    return dict(size=size, copies=k, baseline=old, score=value)


def check(a, copies=0, witness=False):
    n = len(a)
    require(n >= 20 and copies >= 0, "bad board size or number of copies")
    require(all(len(row) == n and set(row) <= {0, 1} for row in a), "not a binary square")
    w = compensation.example(n, "repaired")
    score, ref = audit(a), audit(w)
    e, h = edits(a, w)
    require(len(e)+ref == score+len(h), "population identity")
    depth = {q: gap(n, *q) for q in e | h}
    # Prioritize the entire exterior, then extend to a maximum matching.
    bulk = {q for q in e if depth[q] >= 18}
    inject = maximum(bulk, h)[0]
    require(len(inject) == len(bulk), "bulk matching")
    routed = maximum(e, h, inject)
    unmatched = e-routed[0].keys()
    require(not (unmatched & bulk), "exterior site left unmatched")
    if len(routed[0]) == len(h):
        require(len(unmatched) == score-ref, "ports identity")
    reg = {q for q in e if regular(n, q)}
    protected = {q for q in reg if not 5 <= depth[q] <= 8 and
                 all(not 5 <= depth[z] <= 8 for z in adjacent(q, h))}
    require(len(maximum(protected, h)[0]) == len(protected), "protected Hall")
    match = maximum(reg, h)
    _, chosen, near = match
    gain = len(chosen)-len(near)
    require(audit(install(w, chosen, near)) == ref+gain, "regular splice")
    if gain:
        require(any(5 <= depth[q] <= 8 for q in chosen | near), "rim obstruction")
    # Take a cut with minimal outward leakage among m disjoint eight-shells.
    root = isqrt(len(e))
    hist = [0]*(root+1)
    for q in e:
        if 17 < depth[q] <= 17+8*len(hist):
            hist[(depth[q]-18)//8] += 1
    i = min(range(len(hist)), key=hist.__getitem__)
    r = 17+8*i
    add = {q for q in e if depth[q] <= r}
    delete = neighbours(add, h)
    count = audit(install(w, add, delete))
    require(score <= count+hist[i] and hist[i] <= root, "shell loss")
    require(all(depth[q] <= r+4 for q in add | delete), "cut support")
    result = dict(n=n, P=score, reference=ref, extras=len(e), holes=len(h), bulk=len(bulk),
                  unmatchedExtras=len(unmatched), unmatchedHoles=len(h)-len(routed[0]),
                  regularExtras=len(reg), protected=len(protected), regularDefect=gain,
                  cut=r, width=r+4, compressed=count, leakage=hist[i], root=root)
    if witness:
        result.update(regularCut=certificate(reg, match), routed=certificate(e, routed))
    if copies:
        # In the absence of a gain, exercise the geometric transplant
        # with all regular extras, not a vacuous empty edit.
        use = chosen if gain else reg
        remove = neighbours(use, h)
        require(audit(install(w, use, remove)) == ref+len(use)-len(remove), "base patch")
        result["transplant"] = repeat(n, use, remove, copies)
    return result


def verify():
    for n in (20, 29, 40, 80, 100, 101, 128):
        for name in ("repaired", "seam", "edge"):
            result = check(compensation.example(n, name))
            require(result["regularDefect"] == 0, result)
    for n in (60, 90, 120):
        check(compensation.example(n, "ribbons"))
    bulk = check(switches(160))
    require(bulk["bulk"] > 0 and bulk["P"] == bulk["reference"], "bulk switches")
    check([[(x+y)%2 for x in range(80)] for y in range(80)])
    # A nonempty population-preserving patch on both parity classes.
    for n in (112, 113):
        a = compensation.example(n, "repaired")
        for x, y in ((20, 26), (22, 26), (21, 25), (21, 27)):
            a[y][x] ^= 1
        plus, minus = edits(a, compensation.example(n, "repaired"))
        require(audit(a) == reference_count(n) and
                all(regular(n, q) for q in plus | minus), "interior cross")
        # Smaller spacing also works for this single tiny support.
        N = n+80
        b = compensation.example(N, "repaired")
        for delta in (0, 20, 40):
            b = install(b, {(x+delta, y+delta) for x, y in plus},
                        {(x+delta, y+delta) for x, y in minus})
        require(audit(b) == reference_count(N), "translated cross")
    print("PASS: V8 protected Hall, exterior matching, compression and regular patches.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--file", type=Path)
    group.add_argument("--family", choices=("seam", "edge", "repaired", "ribbons"), default="seam")
    cli.add_argument("--witness", action="store_true")
    cli.add_argument("--copies", type=int, default=0, help="construct side n*(1+20*k); quadratic memory")
    args = cli.parse_args()
    require(args.n >= 20, "n must be at least 20")
    if args.file:
        rows = args.file.read_text(encoding="utf8").splitlines()
        require(len(rows) == args.n, "height mismatch")
        a = [[".0#1".index(c)//2 for c in row] for row in rows]
    else:
        a = compensation.example(args.n, args.family)
    print(json.dumps(check(a, args.copies, args.witness), sort_keys=True))
