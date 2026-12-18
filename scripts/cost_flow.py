"""Check the integer window obstructions directly against the repaired W_128.

Run python scripts/cost_flow.py. No solver, network or Lean installation
is needed. Repeated entries in either signed list encode multiplicities.
"""
from ast import literal_eval
from collections import Counter
import re

from structure import ROOT, build, require, straighten


def read(text, name):
    pattern = rf"(?m)^def {name} : List [^\n]+:=\s*(\[[^\]]+\])"
    values, = re.findall(pattern, text)
    return literal_eval(values)


def check(board, filename, width, height, mass, occupancy):
    text = (ROOT / "GuardStrips" / filename).read_text(encoding="utf8")
    pos = read(text, "positive")
    sources = read(text, "source")
    require(all(12 <= x and x + width <= 38 and 12 <= y and y + height <= 38
                for x, y in sources), "source outside the regular NW corner")
    require(all(0 <= z < 1 << (width * height) for z in pos), "invalid positive mask")
    neg = [sum(board[y + j][x + i] << (width * j + i)
               for j in range(height) for i in range(width)) for x, y in sources]
    require(len(pos) - len(neg) == mass, "signed mass")
    require(5 * occupancy > 3 * mass, "no strict gap")
    require(set(pos).isdisjoint(neg), "unreduced circulation")
    words = Counter(pos)
    words.subtract(neg)
    for w in range(1, width + 1):
        for h in range(1, height + 1):
            across, down, bits = Counter(), Counter(), Counter()
            for z, coefficient in words.items():
                sites = frozenset((i, j) for i in range(w) for j in range(h)
                                  if (z >> (width * j + i)) & 1)
                for i, j in sites:
                    closed = sum(abs(u - i) <= 1 and abs(v - j) <= 1 for u, v in sites)
                    require(closed <= 5, ("invalid fragment", w, h, z, i, j))
                    bits[i, j] += coefficient
                across[frozenset((i, j) for i, j in sites if i < w - 1)] += coefficient
                across[frozenset((i - 1, j) for i, j in sites if i)] -= coefficient
                down[frozenset((i, j) for i, j in sites if j < h - 1)] += coefficient
                down[frozenset((i, j - 1) for i, j in sites if j)] -= coefficient
            require(not any(across.values()) and not any(down.values()),
                    ("unbalanced overlap", w, h))
            require(all(bits[i, j] == occupancy for i in range(w) for j in range(h)),
                    ("nonuniform signed occupancy", w, h))
    print(f"{height}x{width}: +{len(pos)} -{len(neg)}, {len(words)} distinct masks; "
          f"{width * height} crops checked, mass {mass}, occupancy {occupancy}, "
          f"weighted gap {5 * occupancy - 3 * mass}")


def main():
    board = build(128)
    straighten(board)
    check(board, "CostObstruction.lean", 6, 5, 278, 168)
    check(board, "CostTall.lean", 5, 6, 147, 89)


if __name__ == "__main__":
    main()
