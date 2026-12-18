#!/usr/bin/env python3
"""Independent two-column max-plus check for ordinary square boards.

    python scripts/reference_square.py --through 10
    python scripts/reference_square.py --through 10 --compare path/to/solver

The optional executable must take one side n and print P(n)=value.  The
reference algorithm uses neither a decision diagram nor a reflection cut.
Only the standard library is needed. Costs grow exponentially with n.
"""

import argparse
from pathlib import Path
import re
import subprocess


def square(n):
    """Return the exact ordinary, non-wrapping n-by-n capacity."""
    if n < 1:
        raise ValueError("the side must be positive")
    masks = range(1 << n)
    weight = [x.bit_count() for x in masks]
    bits = [1 << x for x in masks]
    all_masks = (1 << len(masks)) - 1
    # For a given row i, how many kings in a neighbouring column touch i?
    rows = [sum(1 << j for j in range(n) if abs(i - j) <= 1) for i in range(n)]
    hits = [[(p & window).bit_count() for p in masks] for window in rows]
    # A set of possible predecessor columns is represented by a Python int.
    # ok[i][k] contains the columns contributing at most k neighbours to i.
    ok = [[sum(bits[p] for p in masks if hits[i][p] <= k)
           for k in range(5)] for i in range(n)]

    # dp[b][s] contains the predecessor columns a for which the best partial
    # score ending in (a,b) is s.  All columns before b have been checked.
    # The fictitious column before the first is 0 and scores nothing.
    dp = [{weight[b]: bits[0]} for b in masks]
    for j in range(n):
        last = j == n - 1
        width = 1 + (j > 0) + (not last)
        following = [0] if last else masks
        nxt = [{} for _ in masks]
        for b, table in enumerate(dp):
            if not table:
                continue
            tests = []
            for i in range(n):
                if b & (1 << i):
                    degree = width * rows[i].bit_count() - 1
                    # Remove the centre before subtracting same-column kings.
                    cap = degree // 2 - (hits[i][b] - 1)
                    tests.append((hits[i], ok[i], cap))
            choices = sorted(table.items(), reverse=True)
            for c in following:
                # Intersect the constraints for all occupied cells of b.
                allowed = all_masks
                for hit, good, cap in tests:
                    remaining = cap - hit[c]
                    if remaining < 0:
                        allowed = 0
                        break
                    allowed &= good[remaining]
                if not allowed:
                    continue
                # First nonempty intersection is max_a DP(a,b).
                for score, predecessors in choices:
                    if allowed & predecessors:
                        value = score + weight[c]
                        dest = nxt[c]
                        dest[value] = dest.get(value, 0) | bits[b]
                        break
        dp = nxt
    # The right boundary was tested with the fictitious empty column c=0.
    return max(dp[0])


def external(executable, n):
    """Read the solver's numeric result; ignore timing and diagnostics."""
    run = subprocess.run(
        [str(executable.resolve(strict=True)), str(n)],
        check=True, capture_output=True, text=True,
    )
    found = re.findall(rf"(?m)^P\({n}\)\s*=\s*(\d+)\b", run.stdout)
    if len(found) != 1:
        raise ValueError(f"expected one P({n}) result, got: {run.stdout!r}")
    return int(found[0])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=9, metavar="N",
                        help="check sides 1 through N (default: 9)")
    parser.add_argument("--compare", type=Path, metavar="SOLVER",
                        help="also compare an independent solver for n >= 2")
    args = parser.parse_args()
    if args.through < 1:
        parser.error("--through must be positive")
    for n in range(1, args.through + 1):
        answer = square(n)
        message = f"P({n})={answer}"
        if args.compare and n >= 2:
            other = external(args.compare, n)
            if other != answer:
                raise SystemExit(f"{message} but external result = {other}")
            message += " match"
        print(message, flush=True)


if __name__ == "__main__":
    main()
