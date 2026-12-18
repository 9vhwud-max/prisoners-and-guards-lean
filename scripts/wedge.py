"""End-only bound and equal-population switch family (V6), Python 3.10+.

python scripts/wedge.py 160
python scripts/wedge.py 160 --word 0x123 --draw
python scripts/wedge.py 160 --file board.txt
Python independently checks concrete boards; universal proofs live in Lean.
"""
import argparse
from functools import lru_cache
import json
from pathlib import Path

import structure
from structure import require


def size(n):
    return max(0, (n - 60) // 20)


def switches(n, word=None):
    a = structure.build(n)
    structure.straighten(a)
    m = size(n)
    word = (1 << (m*m)) - 1 if word is None else word
    require(0 <= word < 1 << (m*m), f"switch word must fit {m*m} bits")
    for i in range(m):
        for j in range(m):
            x, y = 6*m+16+6*j, 5*i+6
            if word >> (i*m+j) & 1:
                for dx, dy in ((0, -1), (0, 1), (-1, 0), (1, 0)):
                    require(a[y+dy][x+dx] == abs(dy), "expected FEF")
                    a[y+dy][x+dx] ^= 1
    return a


def target(t, x, phase):
    if t % 5 < 3:
        return int(t % 5 != 1)
    return (1+x+phase) % 2


def cylinder(a):
    w = len(a[0])
    score = 0
    for y, row in enumerate(a):
        for x, bit in enumerate(row):
            if bit:
                score += 1
                seen = sum(a[j][i % w] for j in range(max(0, y-1), min(y+2, len(a)))
                           for i in (x-1, x, x+1))
                require(seen <= (3 if y in (0, len(a)-1) else 5), ("cylinder", x, y))
    return score


def graft(a):
    """One top-facing arm; choose phases minimizing end disagreements."""
    n = len(a)
    k = (n-20) // 10
    m = e = last = gain = 0
    out = []
    for b in range(k):
        rim = [(t, x) for t in range(5*b, 5*b+5) for d in range(5, 9)
               for x in (t+d, n-1-t-d)]
        phase = min((0, 1), key=lambda p: sum(target(t, x, p) != a[t][x] for t, x in rim))
        for t in range(5*b, 5*b+5):
            row = [target(t, x, phase) for x in range(2*n)]
            for x in range(t+5, n-t-5):
                value = a[t][x]
                gain += value-row[x]
                if min(x, n-1-x) <= t+8:
                    m += value < row[x]
                    e += value > row[x]
                    value = min(value, row[x])
                if t+1 == 5*k:
                    last += value
                    value = 0
                row[x] = value
            out.append(row)
    out += [[u]*(2*n) for u in (1, 0, 1)]
    c = (3*k+2)*(2*n) - cylinder(out)
    require(0 <= c and last <= 21 and gain+c == e+last, "graft balance")
    return m, e, c


@lru_cache(None)
def potential():
    return structure.table()


def measure(a):
    n = len(a)
    k = (n-20) // 10
    old = structure.measure(a, potential())
    m = e = c = over = under = 0
    v = potential()
    for _ in range(4):
        dm, de, dc = graft(a)
        m += dm
        e += de
        c += dc
        a = [list(row) for row in zip(*reversed(a))]
    # Reflect rather than rotate for the word tests: offset means x-y.
    for vflip in (False, True):
        for hflip in (False, True):
            def word(t):
                def site(x, y):
                    return a[n-1-y if vflip else y][n-1-x if hflip else x]
                return sum(site(t+max(d, 0), t+max(-d, 0)) << (d+4) for d in range(-4, 5))
            for j in range(0, 5*k, 5):
                w = [word(t) for t in range(j, j+7)]
                r = v[w[0]][w[1]] + 2*sum(x.bit_count() for x in w[:5]) - 53 - v[w[5]][w[6]]
                over += max(0, r)
                under += max(0, -r)
    score = old["score"]
    require(old["B"] <= 2*m+4 and over <= 13*old["B"], "corner charge")
    require(10*score + 5*under + 10*c <= 6*n*n+2*n+1496+130*m+10*e, "rim theorem")
    require(10*score + 5*under + 10*c <= 6*n*n+2*n+1236+5*over+10*e, "compensated")
    require(m+e <= old["D"], "end distance")
    return dict(n=n, score=score, D=old["D"], E=m+e, missing=m, extra=e,
                breaks=old["B"], over=over, under=under, credit=c)


def verify():
    for n in (20, 29, 30, 39, 40, 61, 80, 99, 100, 160, 161):
        m = size(n)
        a = switches(n)
        r = measure(a)
        require(r["score"] == structure.count(n) and r["E"] == 0 and r["D"] == 4*m*m, r)
        if n >= 160:
            require(n*n <= 400*r["D"], "quadratic distance")
            print("V6 all switches:", json.dumps(r, sort_keys=True))
    a = [[0]*40 for _ in range(40)]
    for t, u in enumerate((511, 419, 345, 349, 495, 387, 409), start=5):
        for d in range(-4, 5):
            a[t+max(-d, 0)][t+max(d, 0)] = u >> (4+d) & 1
    single = measure(a)
    require(single["score"] == 42 and single["over"] == 13, "sharp block")
    print("V6 single-block witness:", json.dumps(single, sort_keys=True))
    boards = set()
    for w in range(16):
        a = switches(100, w)
        r = measure(a)
        require(r["E"] == 0 and r["D"] == 4*w.bit_count() and
                r["score"] == structure.count(100), ("word", w))
        boards.add(bytes(b for row in a for b in row))
    require(len(boards) == 16, "switch injection")
    for n in (40, 41, 80):
        measure([[(i+j) % 2 for i in range(n)] for j in range(n)])
        measure([[1] * n if j%2 == 0 else [0] * n for j in range(n)])
    print("PASS: V6 four cylinder grafts, signed charges, all 16 switch words at n=100.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int)
    g = p.add_mutually_exclusive_group()
    g.add_argument("--word", type=lambda x: int(x, 0), help="default: all on; 0 for the V5 repair")
    g.add_argument("--file", type=Path)
    p.add_argument("--draw", action="store_true")
    args = p.parse_args()
    require(args.n >= 20, "n must be at least 20")
    if args.file:
        rows = args.file.read_text(encoding="utf8").splitlines()
        require(len(rows) == args.n, "height mismatch")
        a = [[".0#1".index(c)//2 for c in row] for row in rows]
    else:
        a = switches(args.n, args.word)
    print(json.dumps(measure(a), sort_keys=True))
    if args.draw:
        for row in a:
            print("".join(".#"[v] for v in row))


if __name__ == "__main__":
    main()
