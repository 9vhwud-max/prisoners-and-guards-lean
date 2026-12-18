#!/usr/bin/env python3
"""Read-only checks for the research notes following commit 6d3acea.

Run from the original project root: python -B research-notes/check.py
Or give a checkout root as argv[1]. Requires Python >= 3.10; no packages.
"""
from itertools import combinations, product
from math import comb
from pathlib import Path
import sys

root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path.cwd()
sys.path.insert(0, str(root / "scripts"))
import seven  # existing bit-set transfer; change only in-memory dimensions


def require(p, what):
    if not p:
        raise AssertionError(what)


def strip(h, start, gain, first, formula, unique, stop):
    """Compare all states, not just terminal scores or digests."""
    N = 1 << h
    seven.H = h
    seven.N = N
    seven.COLUMNS = masks = range(N)
    seven.BITS = [1 << a for a in masks]
    seven.WEIGHT = w = [a.bit_count() for a in masks]
    seven.ALL = (1 << N) - 1
    boundary, allowed = seven.windows()
    table = [[(w[a]+w[b], True) if (1 << b) & boundary[a] else None
              for a in masks] for b in masks]
    saved = None
    values = []
    for n in range(2, stop + 1):
        answer, following = seven.inspect(table, boundary, allowed)
        score, flag = answer
        values.append((n, score, flag))
        if n >= first:
            require(score == formula(n), ("capacity", h, n))
        require(flag == unique(n), ("unique", h, n))
        if n == start:
            saved = table
        if n == start + 2:
            finite = 0
            for b in masks:
                for a in masks:
                    old = saved[b][a]
                    ref = None if old is None else (old[0]+gain, old[1])
                    require(table[b][a] == ref, (h, n, a, b))
                    finite += int(old is not None)
            print(f"h={h}, T({start}+2)=T({start})+{gain}, "
                  f"finite states {finite}/{N*N} (all flags checked)")
        if n >= start + 2:
            require(values[-3][1] + gain == score and values[-3][2] == flag,
                    ("terminal", h, n))
        table = following
    print("  width:score (* unique)", " ".join(
        f"{n}:{s}{'*' if u else ''}" for n, s, u in values))


def graph(h, w, cylinder=False):
    # Coordinates are (row, column). Only the columns can wrap.
    cells = set(product(range(h), range(w)))
    adj = {}
    for i, j in cells:
        adj[i, j] = {(i+a, (j+b) % w if cylinder else j+b)
                     for a, b in product((-1, 0, 1), repeat=2) if a or b} & cells
    return adj


def legal(adj, p):
    return all(2*len(p & adj[v]) <= len(adj[v]) for v in p)


def terminal_checks():
    count = 0
    for h in range(4, 11):
        for w in range(4, 11):
            adj = graph(h, w)
            for parity in range(2):
                p = {v for v in adj if sum(v) % 2 == parity}
                require(legal(adj, p), "checkerboard")
                # Rule II can reuse the removed square only if Rule I worked.
                empty = set(adj) - p
                require(not any(legal(adj, p | {x}) for x in empty), "rule I")
                for old in p:
                    rest = p - {old}
                    # Legality is hereditary: each insertion must work alone.
                    add = [x for x in empty if legal(adj, rest | {x})]
                    require(not any(legal(adj, rest | {x, y})
                                    for x, y in combinations(add, 2)), "rule II")
                count += 1
    print(f"Terminal checkerboards: {count} passed (both game rules)")


def six_rows():
    count = 0
    for k in range(3, 9):
        adj = graph(6, 3*k)
        boards = {}
        orbits = set()
        middle = 0
        for v in range(1 << k):
            cols = [m for j in range(k) for m in
                    (45, 41 if (v >> j) & 1 else 37, 45)]
            p = {(i, j) for i, j in adj if (cols[j] >> i) & 1}
            require(len(p) == 11*k and legal(adj, p), "block word")
            balance = sum(int(i == 2)-int(i == 3) for i, j in p)
            require(balance == k-2*v.bit_count(), "row balance")
            middle += int(abs(balance) == 1)
            boards[v] = p
            orbits.add(min(tuple(sorted((5-i if a else i, 3*k-1-j if b else j)
                                        for i, j in p))
                           for a, b in product(range(2), repeat=2)))
            count += 1
        require(len(orbits) == 2**(k-2)+2**(k//2-1), "orbit count")
        if k % 2:
            require(middle == 2*comb(k, k//2), "middle levels")
        for v, u in combinations(boards, 2):
            diff = boards[v] ^ boards[u]
            require(len(diff) == 2*(v ^ u).bit_count(), "Hamming")
            if len(diff) == 2:
                x, y = diff
                require(y in adj[x], "one king move")
        print(f"k={k}, boards={len(boards)}, orbits={len(orbits)}, balance-one={middle}")
    print("Six-row boards checked:", count)


def frames():
    count = 0
    for q in range(6):
        h = 5*q + 3
        for w in range(4, 22):
            for wrap in (False, True):
                if wrap and w % 2:
                    continue
                adj = graph(h, w, wrap)
                p = {(i, j) for i, j in adj if i % 5 in (0, 2)
                     or (i % 5 in (3, 4) and j % 2 == 1
                         and (wrap or i % 5 != 4 or j != w-1))}
                require(legal(adj, p), ("strip construction", h, w, wrap))
                require(len(p) == (3*q+2)*w - (0 if wrap else q), "strip count")
                count += 1
    print("Open and cylindrical strip constructions:", count)


if __name__ == "__main__":
    strip(8, 11, 10, 4, lambda n: 5*n-1, lambda n: n == 3, 15)
    strip(9, 15, 11, 9, lambda n: (11*n-1)//2,
          lambda n: n in (3, 7) or (n >= 11 and n % 2 == 1), 19)
    terminal_checks()
    six_rows()
    frames()
    print("PASS. These computations are not Lean proofs.")
