#!/usr/bin/env python3
"""A width-five frame construction for the half-dependent kings problem.

Usage: python scripts/rings.py          # finite local certificate
       python scripts/rings.py 101      # also print and audit this board

Coordinates are (x, y), increasing to the right and down. A '#' is a king
(prisoner), '.' is empty (guard). This file uses only the standard library.
"""

import argparse


# The odd corner is a 5 by 5 square. The even corner is a 6 by 6 square
# MINUS its bottom-right cell: that cell belongs to the next frame or core.
ODD = ("#####", ".....", "#####", "#.#.#", "#.#.#")
EVEN = ("######", "#.....", "#.####", "#.#..#", "#.###.", "#.#..-")

# Row masks, bit 0 leftmost. An embedded core has neighbours on all sides;
# the same array need NOT be legal on a stand-alone board.
CORES = [
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [4095, 2049, 3069, 2725, 2717, 2917, 2669, 2965, 2645, 3069, 2049, 4095],
    [5917, 5349, 6077, 5285, 6077, 5349, 5917, 5349, 6077, 5285, 6077, 5349, 5917],
    [16383, 8193, 12285, 10917, 10909, 11749, 10557, 12069, 10733, 11861, 10581, 12285, 8193, 16383],
    [32767, 0, 32767, 21845, 21845, 21845, 32767, 0, 32767, 21845, 21845, 21845, 32767, 0, 32767],
    [65535, 32769, 49149, 43685, 43677, 47077, 42013, 48613, 41917, 48165, 42989, 47445, 42325, 49149, 32769, 65535],
    [85989, 94237, 85989, 96957, 84645, 96957, 85989, 94237, 85989, 96957, 84645, 96957, 118759, 12312, 122871, 81925, 98301],
    [262143, 131073, 196605, 174757, 174749, 188389, 167997, 194501, 169341, 193861, 169917, 192549, 172013, 189781, 169301, 196605, 131073, 262143],
    [393215, 327680, 393215, 333141, 382293, 339877, 387261, 339877, 387261, 339877, 387261, 339877, 387261, 339877, 349533, 349509, 524285, 5, 524285],
    [1048575, 524289, 786429, 699045, 699037, 753125, 673085, 777637, 676541, 777957, 676637, 775397, 688061, 753829, 687981, 759125, 677205, 786429, 524289, 1048575],
    [2097151, 0, 2097151, 1398101, 1398101, 1398101, 2097151, 0, 2097151, 1398101, 1398101, 1398101, 2097151, 0, 2097151, 1398101, 1398101, 1398101, 2097151, 0, 2097151]]

# 17: VerifyHash 299. 21: Howard et al., Fig. 16. See docs/PRIOR_ART_V2.md.
SMALL = [
    [],
    [1],
    [3, 0],
    [7, 0, 7],
    [15, 0, 15, 0],
    [31, 0, 31, 0, 31],
    [63, 0, 63, 45, 0, 63],
    [127, 0, 127, 0, 127, 0, 127],
    [165, 189, 165, 173, 181, 165, 189, 165],
    [511, 0, 511, 341, 84, 341, 511, 0, 511],
    [661, 757, 669, 738, 669, 741, 285, 741, 701, 677],
    [1453, 1317, 1533, 1317, 1453, 1365, 1453, 1317, 1533, 1317, 1453],
    [2046, 2049, 3069, 2725, 2717, 2917, 2669, 2965, 2645, 3069, 2049, 2046],
    [5285, 6077, 5285, 6077, 5285, 6077, 5285, 6077, 5285, 6077, 5285, 6077, 5285],
    [8190, 8193, 12285, 10917, 10909, 11749, 10557, 12069, 10733, 11861, 10581, 12285, 8193, 8190],
    [23405, 20805, 24445, 20805, 24445, 20805, 24445, 20805, 24445, 20805, 24445, 20805, 24445, 20805, 23405],
    [32766, 32769, 49149, 43685, 43677, 47077, 42013, 48613, 41917, 48165, 42989, 47445, 42325, 49149, 32769, 32766],
    [90101, 90125, 85989, 96957, 84645, 96957, 85989, 94237, 85989, 96957, 84645, 96957, 84645, 96957, 85989, 90125, 90101],
    [131070, 131073, 196605, 174757, 174749, 188389, 167997, 194501, 169341, 193861, 169917, 192549, 172013, 189781, 169301, 196605, 131073, 131070],
    [360447, 327680, 393215, 333140, 382293, 339877, 387261, 339877, 387261, 339877, 387261, 339877, 387261, 339877, 349533, 87365, 524285, 5, 524277],
    [524286, 524289, 786429, 699045, 699037, 753125, 673085, 777637, 676541, 777957, 676637, 775397, 688061, 753829, 687981, 759125, 677205, 786429, 524289, 524286],
    [1441781, 1441805, 1376229, 1551037, 1354405, 1551037, 1376229, 1507357, 1376229, 1551037, 1354405, 1551037, 1376229, 1507357, 1376229, 1551037, 1354405, 1551037, 1376229, 1441805, 1441781]]

def frame(n, x, y, cut):
    """Cell of the outer five layers, n >= 22, in local frame coordinates."""
    corner = ODD if n % 2 else EVEN
    k = len(corner)
    for _ in range(4):
        if x < k and y < k:
            if cut and x == 0 and y == (3 if n % 2 else 0):
                return 0
            return int(corner[y][x] == "#")
        if k <= x < n - k and y < 5:
            # Across the straight segment the two alternating rows agree.
            return (1, 0, 1, (x - k) % 2, (x - k) % 2)[y]
        x, y = y, n - 1 - x
    raise ValueError("cell is not in the frame")


def cell(n, x, y, cut=True):
    """Random access, without constructing the intervening frames.

    cut=False means the raw pattern, including an embedded core for n <= 21.
    cut=True uses the stand-alone small boards and erases just four kings
    from the outermost frame on all larger boards.
    """
    if n < 12 and not cut:
        return 0
    if n <= 21 and cut:
        return (SMALL[n][y] >> x) & 1
    depth = min(x, y, n - 1 - x, n - 1 - y)
    offset = 5 * min(depth // 5, max(0, (n - 12) // 10))
    side = n - 2 * offset
    x, y = x - offset, y - offset
    if side <= 21:
        return (CORES[side][y] >> x) & 1
    return frame(side, x, y, cut and not offset)


def board(n, cut=True):
    if n <= 0:
        raise ValueError("side must be positive")
    return [[cell(n, x, y, cut) for x in range(n)] for y in range(n)]


def require(condition, details):
    if not condition:
        raise AssertionError(details)


def audit(a, *, raw=False):
    """Use actual on-board neighbours, independent of the frame description."""
    n = len(a)
    for y, row in enumerate(a):
        for x, occupied in enumerate(row):
            if not occupied:
                continue
            neighbours = [
                a[j][i]
                for j in range(max(0, y - 1), min(n, y + 2))
                for i in range(max(0, x - 1), min(n, x + 2))
                if (i, j) != (x, y)
            ]
            cap = 4 if raw else len(neighbours) // 2
            require(sum(neighbours) <= cap, (n, x, y, raw, neighbours))
    return sum(map(sum, a))


def certificate():
    """Check the templates and the finite representatives of all 3x3 windows.

    Lean checks the full range through side 33. For larger boards
    a centre at depth >= 6 has the same 3x3 window in the raw board
    of side n-10. At depth <= 5 the window sees only the first two
    frames. Reduce n to n-2, replacing each centre coordinate x by
    x if x < 14, else x-2. All small edge distances and the parity
    of every larger distance are preserved. See RingStep.lean.
    This separate implementation also checks six extra board sizes.
    """
    for n in range(12, 22):
        core = CORES[n]
        require(len(core) == n and all(0 <= r < 1 << n for r in core), n)
        count = sum(r.bit_count() for r in core)
        require(5 * (count - 4) >= 3 * n * n - 12, ("core", n))

    for corner, size in ((ODD, 16), (EVEN, 21)):
        require(sum(row.count("#") for row in corner) == size, corner)

    for n in range(1, 40):
        raw_count = audit(board(n, False), raw=True)
        actual = audit(board(n))
        if n >= 22:
            # Each corner contributes 16 (odd) or 21 (even). The length L
            # between corners contributes 2L + 2 floor(L/2) kings per side.
            # Thus every complete frame contains 12n-60, exactly 3/5 of
            # its area. Summing over frames telescopes to 3(n^2-r^2)/5.
            r = 12 + (n - 12) % 10
            c = sum(mask.bit_count() for mask in CORES[r])
            require(raw_count == 3 * (n * n - r * r) // 5 + c, ("raw", n))
            require(actual == raw_count - 4, ("cuts", n))
        require(5 * actual >= 3 * n * n - 12, ("bound", n))
    print("PASS: raw and clipped windows (sizes 1..39), ten cores, frame counts.")
    print("Bound: 5 P(n,n) >= 3 n^2 - 12 for all n >= 1.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int, help="also print an n by n board")
    args = parser.parse_args()
    certificate()
    if args.n is not None:
        a = board(args.n)
        score = audit(a)
        require(5 * score >= 3 * args.n**2 - 12, ("bound", args.n))
        print(f"n={args.n}, prisoners={score}, guards={args.n**2 - score}")
        for row in a:
            print("".join("#" if v else "." for v in row))
