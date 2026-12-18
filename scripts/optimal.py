#!/usr/bin/env python3
"""V3 square construction. No solver or third-party package is required.

python scripts/optimal.py                # check the witnesses and all seams
python scripts/optimal.py 100           # print and audit the constructed board
python scripts/optimal.py 1000 --count  # only compute the construction's size
"""
import argparse
import re
from pathlib import Path
from rings import audit, frame, require

ROOT = Path(__file__).resolve().parents[1]


def load():
    ordinary, cores = {}, {}
    text = (ROOT / "data/square-seeds.txt").read_text(encoding="ascii")
    for block in text.strip().split("\n\n"):
        header, *rows = block.splitlines()
        kind, size, count = header.split()
        n = int(size)
        dst = {"ordinary": ordinary, "core": cores}[kind]
        require(n not in dst and len(rows) == n, header)
        require(all(len(r) == n and set(r) <= set(".#") for r in rows), header)
        require(sum(r.count("#") for r in rows) == int(count), header)
        dst[n] = [[int(c == "#") for c in r] for r in rows]
    require(set(ordinary) == set(range(1, 42)) and set(cores) == set(range(32, 42)),
            "incomplete seed data")
    return ordinary, cores


ORDINARY, CORES = load()


def core_size(n):
    return 32 + (n - 32) % 10


def population(n):
    if n < 1:
        raise ValueError("side must be positive")
    if n <= 41:
        return sum(map(sum, ORDINARY[n]))
    r = core_size(n)
    return 3 * (n*n - r*r) // 5 + sum(map(sum, CORES[r])) - 4


def cell(n, x, y, cut=True):
    """Compute one entry directly from depth instead of stripping recursively."""
    if n < 42 and cut:
        return ORDINARY[n][y][x]
    if n < 32:
        raise ValueError("uncut boards start at 32")
    d = min(x, y, n-1-x, n-1-y)
    a = 5 * min(d // 5, (n - 32) // 10)
    m = n - 2*a
    if m <= 41:
        return CORES[m][y-a][x-a]
    return frame(m, x-a, y-a, cut and not a)


def board(n, cut=True):
    if n < 1:
        raise ValueError("side must be positive")
    return [[cell(n, x, y, cut) for x in range(n)] for y in range(n)]


def compare_masks():
    lean = (ROOT / "GuardStrips/Seeds.lean").read_text(encoding="utf8")
    actual = [(int(n), int(z, 16)) for n, z in
              re.findall(r"if n = (\d+) then 0x([A-F0-9]+) else", lean)]
    expected = [(n, sum(c << (n*y+x) for y, row in enumerate(a) for x, c in enumerate(row)))
                for data in (ORDINARY, CORES) for n, a in sorted(data.items())]
    require(actual == expected, "text data vs Lean constants")


def certificate():
    compare_masks()
    excess = []
    for r in range(32, 42):
        s = audit(CORES[r], raw=True)
        excess.append(5*s - 3*r*r)
    require(excess == [23, 23, 22, 25, 22, 23, 23, 22, 30, 22], excess)
    for n in range(1, 72):
        s = audit(board(n))
        require(s == population(n), ("telescope", n, s))
        e = 5*s - 3*n*n
        require(e >= (-7 if n == 7 else -5), ("deficit", n, e))
        require(n < 15 or e >= 0, ("nonnegative tail", n, e))
        require(n < 21 or e >= 2, ("strict tail", n, e))
        if n >= 42:
            raw = audit(board(n, False), raw=True)
            require(raw == s + 4, ("outer correction", n))
            require(e == excess[core_size(n)-32] - 20, ("residue class", n))
    print("PASS: 41 ordinary boards, 10 embedded cores, all first joins and sizes 1..71.")
    print("Core surpluses in fifths (r=32..41):", *excess)
    print("V3: 5 P(n,n) >= 3 n^2 - 7; >= 3 n^2 for n>=15; >= 3 n^2 + 2 for n>=21.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?")
    parser.add_argument("--count", action="store_true", help="no grid; count by the telescoping identity")
    args = parser.parse_args()
    if args.n is None:
        certificate()
    elif args.n < 1:
        parser.error("n must be positive")
    else:
        n = args.n
        s = population(n)
        print(f"n={n}, constructed={s}, guards={n*n-s}, 5s-3n^2={5*s-3*n*n}")
        if not args.count:
            a = board(n)
            require(audit(a) == s, ("count", n, s))
            for row in a:
                print("".join("#" if v else "." for v in row))
