"""V7 signed compensation on ordinary squares. Standard library only.

python scripts/compensation.py 240 --family seam
python scripts/compensation.py 240 --family ribbons --radius 12
python scripts/compensation.py 40 --file board.txt --flip 15
The selected cover is a certificate, not a search for a maximizing board.
"""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import re

import structure
from structure import require
from wedge import cylinder, potential, switches, target


@lru_cache(None)
def mixed():
    text = (structure.ROOT / "GuardStrips/FluxData.lean").read_text(encoding="ascii")
    rows = [bytes.fromhex(s)[::-1] for s in re.findall(r"0x([a-f0-9]+)", text)]
    require(len(rows) == 512 and all(len(row) == 256 for row in rows), "mixed table")
    return [[row[j//2] >> (4*(j%2)) & 15 for j in range(512)] for row in rows]


def example(n, family):
    if family == "ribbons":
        require(n >= 30 and n % 30 == 0, "ribbons require n=30q+30")
        a = [[0]*n for _ in range(n)]
        for t in range(5, n//2-8):
            w = (409, 319, 483)[t % 3]
            for d in range(-4, 5):
                x, y = t+max(d, 0), t+max(-d, 0)
                for j in (y, n-1-y):
                    for i in (x, n-1-x):
                        a[j][i] = w >> (d+4) & 1
        return a
    a = switches(n, 0)
    if family in ("seam", "edge"):
        seam = family == "seam"
        for j in range(max(0, (n-(40 if seam else 20))//20)):
            x, y = (11, 16) if seam else (14, 6)
            x += 10*j
            y += 10*j
            for dx, dy in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                require(a[y+dy][x+dx] == (abs(dx) if seam else abs(dy)), "switch input")
                a[y+dy][x+dx] ^= 1
    return a


def arm(a, phase, radius):
    n = len(a)
    k = (n-20)//10
    actual = template = missing = extra = clear = shoulder = 0
    graft = []
    holes, excess = set(), set()
    for t in range(5*k):
        row = [target(t, x, phase) for x in range(2*n)]
        for x in range(t+5, n-5-t):
            d = min(x, n-1-x)-t
            v, ref = a[t][x], row[x]
            actual += v
            template += ref
            if d <= 8:
                missing += v < ref
                extra += v > ref
                v = min(v, ref)
            if t+1 == 5*k:
                clear += v
                v = 0
            if v < ref and d <= radius:
                holes.add((t, x))
            if v > ref:
                excess.add((t, x))
                shoulder += d <= 12
            row[x] = v
        graft.append(row)
    graft.extend([[u]*(2*n) for u in (1, 0, 1)])
    base = cylinder(graft)
    credit = (3*k+2)*(2*n) - base
    require(credit >= 0 and actual+credit == template+extra+clear, "credit identity")
    # A sparse cover: remove each graft-only neighbour at most once.
    cover = {(t+i, x+j) for t, x in holes for i in range(-2, 3) for j in range(-2, 3)
             if (t+i, x+j) in excess}
    for t, x in holes:
        graft[t][x] = 1
    for t, x in cover:
        graft[t][x] = 0
    cut = len(holes)-len(cover)
    require(cylinder(graft) == base+cut and cut <= credit, "cut surgery")
    require(missing <= shoulder+credit, "shoulder rebate")
    return actual, template, missing, extra, clear, shoulder, credit, cut


def measure(a, flip=0, radius=8):
    n = len(a)
    require(n >= 20 and 0 <= flip < 16 and radius >= 0, "bad size, plan, or radius")
    k, s0 = divmod(n-20, 10)
    s = s0+20
    v, psi = potential(), mixed()
    old = structure.measure(a, v)
    score = old["score"]
    sides = []
    for vertical in (False, True):
        rows = list(zip(*a)) if vertical else a
        for high in (False, True):
            phase = int(high and n % 2 == 0) ^ (flip >> len(sides) & 1)
            sides.append(arm(rows[::-1] if high else rows, phase, radius))
    actual, template, m, x, clear, y, c, cut = map(sum, zip(*sides))
    seams = over = under = entry = end = bad = 0
    for south in (False, True):
        for east in (False, True):
            def word(t):
                def cell(i, j):
                    return a[n-1-j if south else j][n-1-i if east else i]
                return sum(cell(t+max(d, 0), t+max(-d, 0)) << (4+d) for d in range(-4, 5))
            w = [word(t) for t in range(5*k+2)]
            entry += v[w[0]][w[1]]
            end += v[w[-2]][w[-1]]
            for j in range(0, 5*k, 5):
                block = w[j:j+7]
                mass = sum(b.bit_count() for b in block[:5])
                seams += mass
                fail = not any(structure.fits(block, p) for p in range(4))
                bad += fail
                def delta(table):
                    return table[w[j]][w[j+1]] + 2*mass - 53 - table[w[j+5]][w[j+6]]
                require(delta(psi) <= 7*fail, "mixed Bellman step")
                z = delta(v)
                over += max(0, z)
                under += max(0, -z)
    core = sum(sum(row[5*k:n-5*k]) for row in a[5*k:n-5*k])
    require(bad == old["B"] and score == seams+actual+core, "partition")
    require(template+104*k == 12*s*k+60*k*k and clear <= 4*(s-12), "endpoints")
    rhs = 6*n*n+2*n
    require(10*score+5*under+10*c+5*entry+6*s*s+2*s ==
            rhs+5*over+10*x+5*end+10*core+10*clear, "signed identity")
    require(2*seams <= 212*k+24+7*bad and over <= under+44+7*bad, "flux")
    require(5*score+5*c <= 3*n*n+n+618+35*m+5*x, "improved endpoint theorem")
    unpaid = max(0, over+2*x-2*c)
    debt = max(0, unpaid-under)
    local = max(0, over+2*x-under-2*max(0, m-y))
    picked = max(0, over+2*x-under-2*cut)
    require(debt <= min(local, picked) and 10*score <= rhs+1076+5*debt, "local debt")
    return dict(n=n, P=score, S=seams, B=bad, M=m, X=x, C=c, L=clear, Y=y,
                Hplus=over, Hminus=under, J=unpaid, R=debt, local=local,
                cut=cut, cutDebt=picked, flux=max(0, 7*bad+2*x-2*c))


def verify():
    for n in (20, 29, 30, 39, 40, 59, 60, 61, 80, 99, 100, 160, 161, 240):
        m = max(0, (n-40)//20)
        a = example(n, "seam")
        r = measure(a)
        require(r["P"] == structure.count(n) and r["M"] == r["X"] == m, "seam count")
        require(r["Y"] == 0 and r["local"] == 0 and r["R"] == 0, r)
        require(min(r["Hplus"], r["Hminus"]) >= 3*m and r["B"] >= m, r)
        if n == 240:
            print("V7 seam:", json.dumps(r, sort_keys=True))
        b = example(n, "repaired")
        if n >= 30:
            u, v = measure(b), measure(b, 15)
            require(u["L"] == v["L"]+16, "sharp phase spread")
        u = measure(example(n, "edge"))
        require(u["J"] == 0 and u["X"] >= (n-20)//20 and u["X"] <= u["C"], u)
    a = example(80, "seam")
    for p in range(16):
        r = measure(a, p, 16)
        require(r["C"] == r["X"]+r["L"] and r["R"] == 0, ("phase", p))
    for n in (30, 60, 90, 180):
        r = measure(example(n, "ribbons"))
        require(r["S"] == 360*(n//30-1), r)
    for n in (40, 61):
        measure([[0]*n for _ in range(n)])
        measure([[(i+j)%2 for i in range(n)] for j in range(n)])
        measure(switches(n))
    print("PASS: V7 signed compensation, mixed charges, local cuts and both switch families.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    group = cli.add_mutually_exclusive_group()
    group.add_argument("--family", choices=("seam", "edge", "repaired", "ribbons"), default="seam")
    group.add_argument("--file", type=Path)
    cli.add_argument("--flip", type=int, default=0, help="four-bit constant phase changes")
    cli.add_argument("--radius", type=int, default=8, help="select holes through this offset")
    args = cli.parse_args()
    require(args.n >= 20, "n must be at least 20")
    if args.file:
        rows = args.file.read_text(encoding="utf8").splitlines()
        require(len(rows) == args.n, "height mismatch")
        a = [[".0#1".index(cell)//2 for cell in row] for row in rows]
    else:
        a = example(args.n, args.family)
    print(json.dumps(measure(a, args.flip, args.radius), sort_keys=True))
