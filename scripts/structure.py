"""V5 construction and seam diagnostic. No optimization solver is used.

python scripts/structure.py 100
python scripts/structure.py 1000000 --count
python scripts/structure.py 20 --file layout.txt
The latter expects n rows of .# or 01. Coordinates are zero-based.
"""
import argparse
import json
from pathlib import Path
import re
import runpy
import sys

import surplus
from band_potential import cell

ROOT = Path(__file__).resolve().parents[1]
corner = runpy.run_path(str(ROOT / "research-notes/corner.py"))
improve = corner["improve"]


def require(test, msg):
    if not test:
        raise ValueError(msg)


def count(n):
    return surplus.count(n) + 2 * (n % 2 == 0)


def build(n):
    board = surplus.board(n)
    improve(board)
    return board


def straighten(a):
    """Repair each phase-zero outer arm without changing its population."""
    n = len(a)
    for east in (False, True):
        for south in (False, True):
            if n % 2 == 0 and east != south:
                continue
            x, y = (n-1, n-2) if south else (0, 1)
            i, j = (n-7, n-6) if east else (6, 5)
            require(a[x][i] == 0 and a[y][j] == 1, "repair precondition")
            a[x][i], a[y][j] = 1, 0


def fits(word, p):
    def val(x, y):
        t = min(x, y)
        return cell(t, x - y, word[t], p)
    for t in range(1, 6):
        for d in range(-6, 7):
            x, y = t + max(d, 0), t + max(-d, 0)
            if val(x, y) and sum(val(x+i, y+j) for i in (-1, 0, 1)
                                 for j in (-1, 0, 1)) > 5:
                return False
    return True


def table():
    text = (ROOT / "GuardStrips/BandData.lean").read_text(encoding="utf8")
    v = [bytes.fromhex(s)[::-1] for s in re.findall(r"0x([a-f0-9]+)", text)]
    require(len(v) == 512 and all(len(row) == 512 and max(row) <= 5 for row in v),
            "invalid Bellman data")
    return v


def measure(a, v):
    n = len(a)
    require(n >= 20 and all(len(row) == n and set(row) <= {0, 1} for row in a), "shape")
    score = surplus.audit(a)
    k = (n - 20) // 10
    s = n - 10*k
    arms = fail = loose = seams = distance = 0
    for turn in range(4):
        def trace(t):
            return sum(a[t+max(-d, 0)][t+max(d, 0)] << (d+4) for d in range(-4, 5))
        for j in range(0, 5*k, 5):
            w = [trace(j+t) for t in range(7)]
            m = sum(mask.bit_count() for mask in w[:5])
            seams += m
            if any(fits(w, p) for p in range(4)):
                slack = 53 + v[w[5]][w[6]] - v[w[0]][w[1]] - 2*m
                require(slack >= 0, "Bellman inequality")
                loose += int(slack > 0)
            else:
                fail += 1
            arms += 3*(n-2*j) - 41
            # NW top, NE right, SE bottom, SW left.
            distance += min(sum((a[x][j+t] if turn % 2 else a[j+t][x])
                                != cell(t, x-j-t, 0, p)
                                for t in range(5) for x in range(j+t+5, n-j-t-5))
                            for p in (0, 1))
        # Keep the corner coordinate convention, without transposing its axes.
        if turn % 2 == 0:
            a = [row[::-1] for row in a]
        else:
            a = a[::-1]
    extra = max(0, score - seams - arms - s*s)
    require(extra <= distance and fail <= 2*distance + 4, "geometric charge")
    require(10*score + 5*loose <= 6*n*n + 2*n + 3406 + 210*fail + 10*extra,
            "board stability")
    return dict(n=n, score=score, B=fail, A=extra, U=loose, D=distance)


def verify():
    stored = json.loads((ROOT / "data/square-results.json").read_text(encoding="utf8"))
    require(set(stored) == {str(n) for n in range(14, 22)}, "stored sizes")
    for key, rec in stored.items():
        n = int(key)
        rows = rec["board"]
        require(len(rows) == n and all(len(r) == n and set(r) <= set(".#") for r in rows), key)
        require(surplus.audit([[int(c == '#') for c in row] for row in rows]) == rec["P"], key)
    print("PASS: square witnesses 14..21 (feasibility and score, not upper bounds).")
    corner["cores"]()
    v = table()
    for n in list(range(20, 82)) + [100, 101, 160, 161]:
        a = build(n)
        r = measure(a, v)
        require(r["score"] == count(n) and 3*n*n+n-34 <= 5*r["score"] <= 3*n*n+2*n, n)
        straighten(a)
        straight = measure(a, v)
        require(straight["score"] == r["score"] and straight["D"] == 0, n)
        if n >= 160:
            print("straight arms:", straight)
    print("PASS: V5 corner gains, seams, Bellman slack, geometric charge and bounds.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int)
    m = p.add_mutually_exclusive_group()
    m.add_argument("--count", action="store_true")
    m.add_argument("--file", type=Path)
    m.add_argument("--straight", action="store_true", help="repair arms of the construction")
    args = p.parse_args()
    if args.n < 20:
        sys.exit("n must be at least 20")
    if args.count:
        print("V5 construction (not necessarily optimal):", count(args.n))
    else:
        if args.file:
            rows = args.file.read_text(encoding="utf8").splitlines()
            require(len(rows) == args.n, "incorrect height")
            a = [[".0#1".index(c)//2 for c in row] for row in rows]
        else:
            a = build(args.n)
            if args.straight:
                straighten(a)
        print(measure(a, table()))
