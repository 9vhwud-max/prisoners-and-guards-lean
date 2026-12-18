#!/usr/bin/env python3
"""Independent bitset check for all widths of the seven-row strip.

Run with Python 3.10+ and its standard library: python scripts/seven.py
No input tables, solvers or Lean-generated output are needed.
"""

H = 7
N = 1 << H
COLUMNS = range(N)
BITS = [1 << a for a in COLUMNS]
WEIGHT = [a.bit_count() for a in COLUMNS]
ALL = (1 << N) - 1


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def windows():
    """For each (b,c), a 128-bit mask of all allowed preceding columns a."""
    rows = [((7 << i) >> 1) & (N - 1) for i in range(H)]
    row_counts = [[(a & m).bit_count() for a in COLUMNS] for m in rows]
    # limits[i][q] contains those a with at most q occupied cells near row i.
    limits = [[sum(BITS[a] for a in COLUMNS if counts[a] <= q) for q in range(4)]
              for counts in row_counts]
    boundary, allowed = [], []
    for b in COLUMNS:
        edge, interior = ALL, [ALL] * N
        for i, m in enumerate(rows):
            if not b & (1 << i):
                continue
            cnt, lim = row_counts[i], limits[i]
            size = m.bit_count()
            # A closed window of area A allows (A+1)//2 occupied cells.
            # The boundary has two columns; the interior has three.
            edge &= lim[size - cnt[b]]
            room = (3 * size + 1) // 2 - cnt[b]
            for c in COLUMNS:
                q = room - cnt[c]
                interior[c] &= 0 if q < 0 else lim[min(3, q)]
        boundary.append(edge)
        allowed.append(interior)
    return boundary, allowed


def buckets(row):
    """Group feasible predecessors by score; also mark all nonunique ones."""
    groups, many = {}, 0
    for a, item in enumerate(row):
        if item is not None:
            score, unique = item
            groups[score] = groups.get(score, 0) | BITS[a]
            if not unique:
                many |= BITS[a]
    return sorted(groups.items(), reverse=True), many


def best(groups, many, allowed, gain):
    for score, group in groups:
        winners = group & allowed
        if winners:
            unique = winners.bit_count() == 1 and not (winners & many)
            return score + gain, unique
    return None


def inspect(table, boundary, allowed):
    """table[b][a] corresponds to a prefix ending in a,b (b not checked)."""
    nxt = [[None] * N for _ in COLUMNS]
    final = []
    for b, row in enumerate(table):
        groups, many = buckets(row)
        final.append(best(groups, many, boundary[b], 0))
        for c, mask in enumerate(allowed[b]):
            nxt[c][b] = best(groups, many, mask, WEIGHT[c])
    return best(*buckets(final), ALL, 0), nxt


def prediction(n):
    short = [8, 14, 16, 21, 25, 28, 34, 38, 41, 46, 49, 54, 58]
    score = short[n - 2] if n < 15 else (25 * n - 3) // 6
    return score, n in (2, 3, 5, 9)


def main():
    boundary, allowed = windows()
    pairs = sum(map(int.bit_count, boundary))
    triples = sum(mask.bit_count() for row in allowed for mask in row)
    print(f"h={H} left={pairs} triples={triples}")
    table = [[(WEIGHT[a] + WEIGHT[b], True) if BITS[b] & boundary[a] else None
              for a in COLUMNS] for b in COLUMNS]
    seen = {}
    print("width:optimum/count (1 = unique, 2+ = at least 2)")
    for n in range(2, 101):
        result, nxt = inspect(table, boundary, allowed)
        check(result == prediction(n), ("terminal", n, result))
        score, unique = result
        print(f"{n}:{score}/{'1' if unique else '2+'}", end=" ")
        # Keep every pair in fixed order, including the unreachable ones.
        key = tuple(None if item is None else (item[0] - score, item[1])
                    for row in table for item in row)
        if key in seen:
            start, old_score = seen[key]
            gain = score - old_score
            print(f"\nreachable={N*N - key.count(None)} first={start}->{n} gain={gain}")
            check((start, n, gain) == (18, 24, 25), "unexpected full-vector period")
            # From width 15 the predicted score increases by 25 every six
            # widths, and its uniqueness bit is constantly false.
            print("PASS: seven-row full-vector period, scores and uniqueness.")
            return
        seen[key] = n, score
        table = nxt
    raise AssertionError("no full-vector recurrence")


if __name__ == "__main__":
    main()
