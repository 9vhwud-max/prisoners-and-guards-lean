#!/usr/bin/env python3
"""Exact diagonal-fold loss of ONE active Hall cut (Python 3.10+, stdlib).

  python scripts/fold_loss.py
  python scripts/fold_loss.py --example marked --conflicts
  python scripts/fold_loss.py --example small --subset "[[16,23],[26,31]]"
  python scripts/fold_loss.py --file board.txt --subset-file points.json

Boards: square ASCII rows of .# or 01, occupied = # or 1. Subsets:
JSON arrays of distinct zero-based [column,row] points in the original
board, default all regular requests. Output coordinates are also original,
except conflict vertices, which are [packed x-y, packed y modulo 10].
No answer about other cuts is implied by failure of zero-budget coverage.
An exceeded resource limit is an error, never a partial optimum.
"""
import argparse
import json
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path

from compensation import example
from fold_example import CASES, N, key, overloads, window
from regular_patch import regular
from surplus import audit
from wedge import switches
from wing import require, template

MAX_SIDE = 512
MAX_REQUESTS = 4096
MAX_PHASES = 1536
MAX_EDGES = 4096
MAX_DEPTH = 350
DEFAULT_STATES = 60000


def size_ok(n):
    require(20 <= n <= MAX_SIDE, f"side must be in 20..{MAX_SIDE}")


def load_board(path):
    require(path.stat().st_size <= MAX_SIDE*(MAX_SIDE+2), "board file too large")
    rows = path.read_text(encoding="ascii").splitlines()
    size_ok(len(rows))
    require(all(len(r) == len(rows) and set(r) <= set(".#01") for r in rows),
            "expected a square with one unbroken .#/01 row per line")
    return [[int(c in "#1") for c in r] for r in rows]


def sample(name, size=None):
    if name == "sharp":
        require(size in (None, 120), "sharp requires side 120")
        board = example(120, "repaired")
        additions = [(18, 14), (26, 24), (27, 24), (26, 26), (28, 26)]
        holes = [(18, 13), (19, 15), (26, 23), (27, 23),
                 (26, 25), (28, 25), (25, 26), (27, 26)]
        for x, y in additions + holes:
            board[y][x] ^= 1
        return board
    if name in CASES:
        require(size in (None, N), f"{name} requires side {N}")
        board = example(N, "repaired")
        add, delete = CASES[name][:2]
        for x, y in add | delete:
            board[y][x] ^= 1
        return board
    n = (150 if name == "ribbons" else 160) if size is None else size
    size_ok(n)
    return switches(n) if name == "switches" else example(n, name)


def subset(text):
    require(len(text) <= 1024*1024, "subset JSON too large")
    raw = json.loads(text)
    require(isinstance(raw, list) and all(isinstance(p, list) and len(p) == 2 and
            all(type(x) is int for x in p) for p in raw), "expected [[x,y],...]")
    points = set(map(tuple, raw))
    require(len(points) == len(raw), "duplicate subset point")
    return points


def pack(n, p):
    """Normal.pack on board cells; even off-diagonal corners shift by five."""
    x, y = p
    east, south = 2*x >= n, 2*y >= n
    shift = 20 + 10*n*east + 20*n*south + 5*(east != south and n % 2 == 0)
    return min(x, n-1-x)+shift, min(y, n-1-y)+shift


def prune(board, selected):
    """Active centres use the union of the two FULL boards before pruning."""
    n = len(board)
    size_ok(n)
    require(all(len(row) == n and set(row) <= {0, 1} for row in board), "bad board")
    audit(board)
    base = example(n, "repaired")
    requests = {(x, y) for y, row in enumerate(board) for x, b in enumerate(row)
                if b and not base[y][x] and regular(n, (x, y))}
    q = requests if selected is None else selected
    require(q <= requests, f"not regular requests: {sorted(q-requests)[:5]}")
    require(len(q) <= MAX_REQUESTS, f"cut exceeds {MAX_REQUESTS} requests")
    holes = set()
    for p in q:
        # Every such centre is interior; its closed cap is five.
        for x, y in window(p):
            if not (base[y][x] or (x, y) == p):
                continue
            cells = window((x, y))
            if sum(base[j][i] or board[j][i] for i, j in cells) <= 5:
                continue
            holes.update((i, j) for i, j in cells if base[j][i] and not board[j][i]
                         and (board[y][x] or (x, y) == (i, j)))
    old = sum(map(sum, base))
    for x, y in q | holes:
        base[y][x] ^= 1
    require(audit(base) == old+len(q)-len(holes), "prune balance")
    return q, holes


def conflicts(reps, erased):
    """Inclusion-minimal forbidden sets of addition phases, rank at most five.

    The original template has at least four occupants per closed window
    (Fold.floor_four), hence at most five distinct insertable phases.

    In a closed 3x3 window all nine phases are distinct. Count the fixed
    occupants after ALL periodic deletions. A new centre must be selected
    itself; at an old centre only the neighbouring additions are variable.
    No violation can occur outside these windows by monotonicity.
    """
    edges = set()
    centres = {key(z): z for p in reps.values() for z in window(p)}
    for phase, z in centres.items():
        fixed, choices = set(), set()
        for p in window(z):
            a = key(p)
            if a in reps:
                choices.add(a)
            elif a not in erased and template(*p):
                fixed.add(a)
        if phase not in fixed and phase not in choices:
            continue
        forced = choices & {phase}
        need = max(0, 6-len(fixed)-len(forced))
        for extra in combinations(sorted(choices-forced), need):
            edge = frozenset(extra) | forced
            require(1 <= len(edge) <= 5, "invalid conflict rank")
            edges.add(edge)
            require(len(edges) <= MAX_EDGES, f"more than {MAX_EDGES} raw conflicts")
    minimal = [tuple(sorted(edge)) for edge in edges
               if not any(frozenset(t) in edges for k in range(1, len(edge))
                          for t in combinations(edge, k))]
    return sorted(minimal, key=lambda e: (len(e), e))


def hitting_set(edges, limit):
    """Branch on a shortest uncovered edge and memoize the residual edge mask."""
    labels = sorted({a for edge in edges for a in edge})
    number = {a: i for i, a in enumerate(labels)}
    incident = [0]*len(labels)
    for j, edge in enumerate(edges):
        for a in edge:
            incident[number[a]] |= 1 << j
    states = 0

    @cache
    def solve(mask):
        nonlocal states
        if not mask:
            return 0
        states += 1
        require(states <= limit, f"state cap {limit} exceeded; optimum not computed")
        j = (mask & -mask).bit_length()-1
        best = None
        for a in edges[j]:
            i = number[a]
            candidate = (1 << i) | solve(mask & ~incident[i])
            if best is None or candidate.bit_count() < best.bit_count():
                best = candidate
        return best

    # Separate disconnected components before searching. Build the component
    # by following shared vertices, without materializing a quadratic graph.
    remaining = (1 << len(edges))-1
    chosen = 0
    while remaining:
        fringe = remaining & -remaining
        component = 0
        while fringe:
            flag = fringe & -fringe
            component |= flag
            for a in edges[flag.bit_length()-1]:
                fringe |= incident[number[a]]
            fringe &= ~component
        require(component.bit_count() <= MAX_DEPTH,
                f"component exceeds {MAX_DEPTH} edges; optimum not computed")
        remaining &= ~component
        chosen |= solve(component)
        solve.cache_clear()
    answer = {a for i, a in enumerate(labels) if (chosen >> i) & 1}
    require(all(answer.intersection(edge) for edge in edges), "missed conflict")
    return answer, states


def analyze(board, selected=None, limit=DEFAULT_STATES, details=False):
    n = len(board)
    q, holes = prune(board, selected)
    by_phase = {}
    for p in sorted(q):
        u = pack(n, p)
        require(template(*u) == 0, ("occupied insertion", p, u))
        by_phase.setdefault(key(u), p)
    require(len(by_phase) <= MAX_PHASES, f"more than {MAX_PHASES} addition phases")
    reps = {a: pack(n, p) for a, p in by_phase.items()}
    packed_holes = {pack(n, p) for p in holes}
    require(len(packed_holes) == len(holes) and all(template(*p) for p in packed_holes),
            "packing mismatch at deletions")
    erased = set(map(key, packed_holes))
    require(not erased.intersection(reps), "inconsistent phase")
    edges = conflicts(reps, erased)
    hit, states = hitting_set(edges, limit)
    kept = {p for a, p in by_phase.items() if a not in hit}
    dropped = q-kept
    # Independent direct lift check: evaluate the occupied centres themselves,
    # not the conflict masks produced above.
    lifted = {pack(n, p) for p in kept}
    require(len(set(map(key, lifted))) == len(kept), "duplicate retained phase")
    require(not lifted or not overloads(lifted, packed_holes), "unsafe periodic lift")
    forced = len(q)-len(reps)
    savings = len(holes)-len(erased)
    require(len(dropped) == forced+len(hit), "loss identity")
    gain = len(kept)-len(erased)
    require(gain == len(q)-len(holes)+savings-len(dropped), "fold balance")
    out = dict(status="exact", n=n, requests=len(q), active_holes=len(holes),
               cut_difference=len(q)-len(holes), addition_phases=len(reps),
               deletion_phases=len(erased), forced_duplicate_drops=forced,
               hitting_number=len(hit), minimum_loss=len(dropped), savings=savings,
               minimum_budget=max(0, len(dropped)-savings), covered_zero=len(dropped) <= savings,
               folded_gain=gain, edges_by_rank=dict(sorted(Counter(map(len, edges)).items())),
               search_states=states, kept=sorted(kept), dropped=sorted(dropped),
               active_neighbours=sorted(holes))
    if details:
        out.update(conflict_phases=edges, dropped_phases=sorted(hit))
    return out


def regression():
    for name, (add, holes, _, _, _, savings) in CASES.items():
        out = analyze(sample(name))
        require((out["requests"], out["active_neighbours"], out["minimum_loss"],
                 out["savings"]) == (len(add), sorted(holes), 1, savings), name)
        print(f"{name}: |Q|={len(add)}, |N|={len(holes)}, minimum loss=1, "
              f"savings={savings}, budget={out['minimum_budget']}")
    empty = analyze(sample("small"), set())
    require(empty["minimum_loss"] == empty["active_holes"] == 0, "empty cut")
    duplicate = analyze(sample("seam", 160))
    require(0 < duplicate["forced_duplicate_drops"] == duplicate["minimum_loss"]
            == duplicate["savings"], "duplicate phases")
    sharp = analyze(sample("sharp"))
    require(sharp["edges_by_rank"] == {5: 1} and sharp["addition_phases"] == 5
            and sharp["deletion_phases"] == 8 and sharp["minimum_loss"] == 1, "rank five")
    print("PASS: three explicit edits, empty cut, repeated phases and sharp rank five.")


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--file", type=Path)
    source.add_argument("--example", choices=[*CASES, "sharp", "repaired", "seam", "edge", "switches", "ribbons"])
    parser.add_argument("--size", type=int, help="board order for a generated example")
    cut = parser.add_mutually_exclusive_group()
    cut.add_argument("--subset", help="JSON coordinate list (otherwise all regular additions)")
    cut.add_argument("--subset-file", type=Path)
    parser.add_argument("--states", type=int, default=DEFAULT_STATES, help="exact search state cap")
    parser.add_argument("--conflicts", action="store_true", help="include all minimal phase conflicts")
    args = parser.parse_args()
    try:
        require(1 <= args.states <= 500000, "state cap must be in 1..500000")
        if not args.file and not args.example:
            require(args.size is None and args.subset is None and not args.subset_file
                    and not args.conflicts, "specify --example or --file")
            regression()
            return
        if args.file:
            require(args.size is None, "--file already determines the board order")
            board = load_board(args.file)
        else:
            board = sample(args.example, args.size)
        q = None
        if args.subset_file:
            require(args.subset_file.stat().st_size <= 1024*1024, "subset JSON too large")
            q = subset(args.subset_file.read_text(encoding="utf8"))
        elif args.subset is not None:
            q = subset(args.subset)
        print(json.dumps(analyze(board, q, args.states, args.conflicts), sort_keys=True))
    except (AssertionError, OSError, ValueError, RecursionError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
