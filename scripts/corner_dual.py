#!/usr/bin/env python3
"""Check the signed 5x5 window certificate and its 4x5 projection.

Run python scripts/corner_dual.py. Only integer checks are used. The two
supports and coordinates are read as literals, not evaluated as Lean.
"""
from ast import literal_eval
from collections import Counter
import re

from structure import ROOT, build, require, straighten


def read(text, name):
    pattern = rf"(?m)^def {name} : List [^\n]+:=\s*(\[[^\]]+\])"
    entry, = re.findall(pattern, text)
    return literal_eval(entry)


def window(board, x, y):
    return sum(board[y+i][x+j] << (5*i+j) for i in range(5) for j in range(5))


def sites(word, height):
    return {(i, j) for i in range(height) for j in range(5)
            if word >> (5*i+j) & 1}


def check(positive, negative, height):
    # Ordinary local-window rule: every occupied cell already sees at most
    # four occupied neighbours inside the fragment, even on its boundary.
    hflow, vflow = Counter(), Counter()
    totals = []
    for words, sign in ((positive, 1), (negative, -1)):
        population = 0
        for word in words:
            cells = sites(word, height)
            population += len(cells)
            for i, j in cells:
                size = sum(abs(i-u) <= 1 and abs(j-v) <= 1 for u, v in cells)
                require(size <= 5, ("invalid window", word, i, j))
            hflow[frozenset((i, j) for i, j in cells if j < 4)] += sign
            hflow[frozenset((i, j-1) for i, j in cells if j)] -= sign
            vflow[frozenset((i, j) for i, j in cells if i < height-1)] += sign
            vflow[frozenset((i-1, j) for i, j in cells if i)] -= sign
        totals.append(population)
    require(not any(hflow.values()) and not any(vflow.values()), "unbalanced flow")
    excess = totals[0] - totals[1] - 3*height*(len(positive)-len(negative))
    require(excess == 2*height, ("gap", height, totals, excess))
    print(f"{height}x5 balanced: populations {totals[0]} and {totals[1]}, "
          f"residual gap {excess}K")


def main():
    text = (ROOT / "GuardStrips/CornerFlow.lean").read_text(encoding="utf-8")
    p, n, coords = (read(text, key) for key in ("P", "N", "source"))
    require((len(p), len(n), len(set(p+n))) == (73, 37, 110), "support sizes")
    require(all(0 <= z < 1 << 25 for z in p+n), "encoding")
    require(all(12 <= x <= 24 and 12 <= y <= 21 for x, y in coords), "coordinates")
    board = build(128)
    straighten(board)
    require([window(board, x, y) for x, y in coords] == n, "reference mismatch")
    print(f"{len(p)} positive, {len(n)} negative; every negative read from NW of side 128")
    for i in range(25):
        count_p = sum((z >> i) & 1 for z in p)
        count_n = sum((z >> i) & 1 for z in n)
        require(count_p - count_n == 22, ("bit imbalance", i))
    print("signed mass 36, signed occupancy 22 at all 25 positions")
    for height in (5, 4):
        check(p, n, height)


if __name__ == "__main__":
    main()
