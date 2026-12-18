r"""Search for a positive regular patch of the repaired square.

The infinite-length strip check needs C++17, not an external solver:
  c++ -O3 -std=c++17 scripts/patch_transfer.cpp -o patch_transfer
  python scripts/patch_search.py --engine ./patch_transfer --verify
  python scripts/patch_search.py --engine ./patch_transfer --strip -4 9
In an MSVC developer prompt use
  cl /O2 /EHsc /std:c++17 scripts\patch_transfer.cpp
  python scripts\patch_search.py --engine patch_transfer.exe --strip -4 9

Optional independent, finite CP-SAT experiment (pip install ortools):
  python scripts/patch_search.py --box 20 20 9 9 --seconds 5
  python scripts/patch_search.py --band 21 20 7 20 --save board.txt
Always recheck a positive witness with regular_patch.py N --file board.txt.
Coordinates are zero-based, from the chosen corner toward the interior.
The numerical searches are not Lean computations.
"""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import subprocess

import compensation
from regular_patch import check, regular
from structure import require


def template(x, y):
    """Regular NW corner, extended by its (10,10) period."""
    t, p = min(x, y), max(x, y)
    masks = (223, 288, 255, 458, 21, 511, 160, 415, 373, 170)
    if abs(x-y) <= 4:
        return masks[t % 10] >> (4+x-y) & 1
    if t % 5 < 3:
        return int(t % 5 != 1)
    return (1+p) % 2


def frame(lo, hi):
    """The four frozen digits per side include all read-only neighbours."""
    return ["".join(str(template(y+d, y)) for d in range(lo-4, hi+5)) for y in range(10)]


def certified(board, save):
    """Recompute the full square, every degree, the gain and a regular cut."""
    result = check(board)
    require(result["P"] > result["reference"] and result["regularDefect"] > 0,
            "failed independent witness check")
    require(result["regularExtras"] == result["extras"], "addition outside regular region")
    w = compensation.example(len(board), "repaired")
    changed = [(x, y) for y, row in enumerate(board) for x, c in enumerate(row) if w[y][x] != c]
    require(all(regular(len(board), p) for p in changed), "irregular support")
    result.update(add=[p for p in changed if board[p[1]][p[0]]],
                  remove=[p for p in changed if not board[p[1]][p[0]]])
    if save:
        text = "".join("".join(".#"[c] for c in row)+"\n" for row in board)
        with save.open("x", encoding="ascii") as out:
            out.write(text)
        require(save.read_text(encoding="ascii") == text, "saved witness mismatch")
        result["file"] = str(save.resolve())
    return result


def direct(rows, periods):
    """Independent small-width audit: enumerate triples of rows directly.

    Unlike the production transfer this performs no in-place bit updates.
    Keys are the last two editable masks, older first. Scores are gains
    over the unchanged periodic background.
    """
    w = len(rows[0])-8
    ref = [int(s[4:-4][::-1], 2) for s in rows]
    off = [int(s[::-1], 2) ^ (m << 4) for s, m in zip(rows, ref)]

    @lru_cache(None)
    def successors(t, a, b):
        aa, bb = off[t-2] | (a << 4), off[t-1] | (b << 4)
        choices = []
        for c in range(1 << w):
            cc = off[t] | (c << 4)
            for j in range(2, w+6):
                if not ((bb >> j) & 1):
                    continue
                count = sum(((m >> (j-i)) & 7).bit_count() for i, m in enumerate((aa, bb, cc)))
                if count > 5:
                    break
            else:
                choices.append(c)
        return choices

    base = ref[8], ref[9]
    best, history = {base: 0}, []
    for _ in range(periods):
        for t in range(10):
            nxt = {}
            for (a, b), score in best.items():
                for c in successors(t, a, b):
                    value = score + c.bit_count()-ref[t].bit_count()
                    nxt[b, c] = max(value, nxt.get((b, c), value))
            best = nxt
        history.append((sum(value+128 for value in best.values()), best[base]))
    return history


def strip(engine, lo, hi, periods=6, save=None):
    """Only x-y in the inclusive interval [lo,hi] may change.

    Closure is conclusive for the given strip, regardless of patch length.
    Without closure the bound covers just the indicated number of periods
    when padded to start at phase zero and end with two reference rows.
    """
    width = hi-lo+1
    require(2 <= width <= 14 and 1 <= periods <= 10000, "bad width or period cap")
    rows = frame(lo, hi)
    data = f"{width} {periods}\n"+"\n".join(rows)+"\n"
    out = subprocess.run([str(engine.resolve(strict=True))], input=data, capture_output=True,
                         text=True, check=True)
    history, path = [], None
    for line in out.stdout.splitlines():
        items = line.split()
        if items[0] == "witness":
            require(path is None, "duplicate witness")
            path = list(map(int, items[1:]))
            continue
        k, mass, gain = map(int, items)
        before = history[-1][0] if history else 128
        require(k == len(history)+1 and before <= mass <= 255*(4**width) and gain >= 0,
                "bad period ledger")
        history.append((mass, gain))
    require(1 <= len(history) <= periods, "incomplete ledger")
    if width <= 4:
        require(history == direct(rows, len(history)), "independent transfer mismatch")
    closed = history[-1][0] == (history[-2][0] if len(history) > 1 else 128)
    gain = history[-1][1]
    result = dict(strip=[lo, hi], width=width, periods=len(history),
                  sums=[x for x, _ in history], gain=gain)
    if gain > 0:
        require(path is not None and len(path) == 10*len(history), "missing witness")
        start = max(30, 10*((12-lo+9)//10))
        n = 2*(start+len(path)+max(hi, 0)+40)
        board = compensation.example(n, "repaired")
        for y, mask in enumerate(path, start):
            require(0 <= mask < 1 << width, "invalid row mask")
            for j in range(width):
                x = y+lo+j
                require(board[y][x] == template(x, y), "wrong reference phase")
                board[y][x] = mask >> j & 1
        report = certified(board, save)
        require(report["P"]-report["reference"] == gain, "wrong return gain")
        result.update(status="WITNESS", witness=report)
    else:
        require(path is None and (closed or len(history) == periods), "premature stop")
        result.update(status="CLOSED" if closed else "PERIOD_LIMIT")
    return result


def finite(n, corner, shape, region, seconds, save=None):
    """Optional CP-SAT: fix all cells outside one box or one sheared box."""
    from ortools.sat.python import cp_model
    x0, y0, width, height = region
    require(min(width, height, seconds) > 0 and shape in ("box", "band"), "bad window")
    points = set()
    for i in range(height):
        y = y0+i
        for j in range(width):
            x = x0+j+(i if shape == "band" else 0)
            points.add((n-1-x if "e" in corner else x, n-1-y if "s" in corner else y))
    require(all(regular(n, p) for p in points), "window leaves regular region")
    board = compensation.example(n, "repaired")
    model = cp_model.CpModel()
    variables = {p: model.new_bool_var("") for p in sorted(points)}
    affected = {(x+i, y+j) for x, y in points for i in (-1, 0, 1) for j in (-1, 0, 1)}
    for x, y in sorted(affected):
        if (x, y) not in points and not board[y][x]:
            continue
        adj = [(x+i, y+j) for i in (-1, 0, 1) for j in (-1, 0, 1) if i or j]
        free = [variables[p] for p in adj if p in points]
        cap = 4-sum(board[j][i] for i, j in adj if (i, j) not in points)
        if cap >= len(free):
            continue
        if (x, y) not in points:
            model.add(sum(free) <= cap)
        elif cap < 0:
            model.add(variables[x, y] == 0)
        else:
            # Equivalent to: if centre is occupied then sum(free) <= cap.
            model.add(sum(free)+(len(free)-cap)*variables[x, y] <= len(free))
    model.add(sum(variables.values()) >= 1+sum(board[y][x] for x, y in points))
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.linearization_level = 2
    status = solver.solve(model)
    result = dict(n=n, corner=corner, shape=shape, region=region, status=solver.status_name(status))
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        for (x, y), value in variables.items():
            board[y][x] = solver.value(value)
        result["witness"] = certified(board, save)
    return result


def verify(engine):
    for n in (180, 181):
        b = compensation.example(n, "repaired")
        for corner in ("nw", "ne", "sw", "se"):
            shift = 5 if n % 2 == 0 and corner in ("ne", "sw") else 0
            for x in range(10, (n-50)//2+1):
                for y in range(10, (n-50)//2+1):
                    value = b[n-1-y if "s" in corner else y][n-1-x if "e" in corner else x]
                    require(template(x+shift, y+shift) == value, "corner mismatch")
    for w in range(2, 5):
        for lo in (-9, -2, 0, 4):
            report = strip(engine, lo, lo+w-1)
            require(report["status"] == "CLOSED", report)
    # Deliberately non-template background: test the recovery path even
    # when no positive patch is known for the actual problem.
    empty = ["0"*11]*10
    inp = "3 1\n"+"\n".join(empty)+"\n"
    output = subprocess.run([str(engine.resolve(strict=True))], input=inp, text=True,
                            capture_output=True, check=True).stdout.splitlines()
    k, mass, score = map(int, output[0].split())
    label, *path = output[1].split()
    path = list(map(int, path))
    require(k == 1 and score > 0 and direct(empty, 1) == [(mass, score)], "synthetic return")
    require(label == "witness" and len(path) == 10 and path[-2:] == [0, 0], "synthetic path")
    points = {(y+j, y) for y, row in enumerate(path) for j in range(3) if row >> j & 1}
    require(len(points) == score and
            all(sum((x+i, y+j) in points for i in (-1, 0, 1) for j in (-1, 0, 1)) <= 5
                for x, y in points), "synthetic legality")
    print("PASS: periodic template, 12 direct transfer comparisons and synthetic recovery.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    group = cli.add_mutually_exclusive_group(required=True)
    group.add_argument("--strip", nargs=2, type=int, metavar=("LOW", "HIGH"))
    group.add_argument("--verify", action="store_true")
    for key in ("box", "band"):
        group.add_argument("--"+key, nargs=4, type=int, metavar=("X", "Y", "W", "H"))
    cli.add_argument("--engine", type=Path, help="path to compiled patch_transfer")
    cli.add_argument("--periods", type=int, default=6, help="maximum full periods")
    cli.add_argument("--n", type=int, default=180, help="finite square side")
    cli.add_argument("--corner", choices=("nw", "ne", "sw", "se"), default="nw")
    cli.add_argument("--seconds", type=float, default=5, help="CP-SAT time limit")
    cli.add_argument("--save", type=Path, help="create this file only on a verified improvement")
    args = cli.parse_args()
    if (args.verify or args.strip) and args.engine is None:
        cli.error("--verify and --strip require --engine")
    if args.verify:
        verify(args.engine)
    elif args.strip:
        print(json.dumps(strip(args.engine, *args.strip, args.periods, args.save), sort_keys=True))
    else:
        shape = "box" if args.box else "band"
        print(json.dumps(finite(args.n, args.corner, shape, args.box or args.band,
                                args.seconds, args.save), sort_keys=True))
