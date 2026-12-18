#!/usr/bin/env python3
"""Check strip and square certificates with Python 3.10+ and its standard library.

Run: python scripts/verify.py [--cap 5]
Counts distinguish all placements, with no quotient by board symmetries.
The DP does not use any proposed period or formula to construct its vectors.
"""

import argparse
from itertools import product


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def direct_column(height, board, j):
    """Reference test: explicitly visit every existing king neighbor."""
    for i in range(height):
        if not (board[j] >> i) & 1:
            continue
        balance = 0
        for r in range(max(0, i - 1), min(height, i + 2)):
            for k in range(max(0, j - 1), min(len(board), j + 2)):
                if (r, k) != (i, j):
                    balance += -1 if (board[k] >> r) & 1 else 1
        if balance < 0:
            return False
    return True


def brute_force(height, width, cap):
    """Enumerate individual boards, without using any transition tables."""
    best, count = -1, 0
    for board in product(range(1 << height), repeat=width):
        if all(direct_column(height, board, j) for j in range(width)):
            total = sum(map(int.bit_count, board))
            if total > best:
                best, count = total, 1
            elif total == best:
                count += 1
    return best, min(count, cap)


def transitions(height):
    """Return valid left boundaries and successors of all two-column states."""
    size = 1 << height
    cols = range(size)
    # A mask comprises the focal row and its existing neighbor rows.
    masks = [((7 << r) >> 1) & (size - 1) for r in range(height)]
    occupied = [[m for r, m in enumerate(masks) if (b >> r) & 1] for b in cols]

    def valid(a, b, c, span):
        # The central prisoner is counted in the closed block, then removed.
        for mask in occupied[b]:
            total = (a & mask).bit_count() + (b & mask).bit_count() + (c & mask).bit_count()
            if 2 * (total - 1) > span * mask.bit_count() - 1:
                return False
        return True

    left, edges = set(), {}
    for a, b in product(cols, repeat=2):
        at_edge = valid(0, a, b, 2)
        check(at_edge == direct_column(height, (a, b), 0), ("edge", height, a, b))
        if at_edge:
            left.add((a, b))
        edges[a, b] = []
        for c in cols:
            inside = valid(a, b, c, 3)
            check(inside == direct_column(height, (a, b, c), 1), ("triple", height, a, b, c))
            if inside:
                edges[a, b].append((b, c))
    return left, edges


def advance(vector, edges, cap):
    """Append a column, checking the old final column but not the new one."""
    new = {}
    for state, (score, ways) in vector.items():
        for target in edges[state]:
            candidate = score + target[1].bit_count()
            best, count = new.get(target, (-1, 0))
            if candidate > best:
                new[target] = candidate, ways
            elif candidate == best:
                new[target] = best, min(cap, count + ways)
    return new


def finish(vector, left, cap):
    # Reflect the left boundary test to certify the last column.
    valid = [value for (a, b), value in vector.items() if (b, a) in left]
    best = max(score for score, _ in valid)
    return best, min(cap, sum(count for score, count in valid if score == best))


def predicted_score(h, n):
    """Claim for width n >= max(2, h)."""
    if h == 1:
        return 2 * n // 3
    if h == 2:
        return n if n in (2, 4) else n + 1
    if h == 3:
        return 2 * n
    if h == 4:
        q, r = divmod(n, 8)
        return 18 * q + (1, 3, 5, 8, 10, 12, 14, 16)[r] - int(n in (4, 12))
    if h == 5:
        return 3 * n
    if h == 6:
        return 11 * n // 3
    raise ValueError(h)


def predicted_unique(h, n):
    """Claim for strictly rectangular boards, n > h."""
    return {
        1: n % 3 == 0,
        2: n in (3, 5, 7),
        3: True,
        4: n == 5,
        5: n in (7, 10) or n >= 12,
        6: False,
    }[h]


def verify(h, cap):
    left, edges = transitions(h)
    vector = {s: (sum(map(int.bit_count, s)), 1) for s in left}
    seen, outcomes = {}, {}
    for n in range(2, 101):  # A missing recurrence is a test failure.
        score, count = outcomes[n] = finish(vector, left, cap)
        if h * n <= 12:
            check(brute_force(h, n, cap) == (score, count), ("enumeration", h, n))
        if n >= h:
            check(score == predicted_score(h, n), ("score", h, n))
        if n > h:
            check((count == 1) == predicted_unique(h, n), ("uniqueness", h, n))

        # Equality means every reachable pair agrees, not just the final answer.
        # An omitted pair is unreachable; its identity is part of the signature.
        key = tuple(sorted((a, b, x - score, y) for (a, b), (x, y) in vector.items()))
        if key in seen:
            start, base = seen[key]
            period, gain = n - start, score - base
            break
        seen[key] = n, score
        vector = advance(vector, edges, cap)
    else:
        raise AssertionError(f"No full-vector recurrence for h={h}")

    # Check compatibility with the periodic tails of the proposed formulas.
    # Each tail is affine-periodic from the indicated threshold.
    threshold, step, delta = {
        1: (2, 3, 2), 2: (8, 1, 1), 3: (4, 1, 2),
        4: (13, 8, 18), 5: (12, 1, 3), 6: (7, 3, 11),
    }[h]
    check(start >= threshold and period % step == 0 and gain == period // step * delta,
          ("incompatible recurrence", h, start, period, gain))
    print(f"h={h} left={len(left)} triples={sum(map(len, edges.values()))} "
          f"reachable={len(vector)} first={start}->{n} gain={gain}")
    row = []
    for width, (score, count) in outcomes.items():
        multiplicity = str(count) if count < cap else f"{cap}+"
        row.append(f"{width}:{score}/{multiplicity}")
    print("  " + " ".join(row))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cap", type=int, choices=(2, 5), default=2,
                        help="saturate tied counts at this value (default: 2)")
    cap = parser.parse_args().cap
    print(f"cap={cap}; width:optimum/count (1 = unique, {cap}+ = at least {cap})")
    for height in range(1, 7):
        verify(height, cap)
    print("PASS: local rules, small boards, full-vector recurrences, scores and uniqueness.")
    import rings
    import seven
    rings.certificate()
    seven.main()
    import optimal
    import weights
    optimal.certificate()
    weights.certificate()
    import digits
    import surplus
    print(digits.certificate())
    surplus.verify()
    import structure
    structure.verify()
    import wedge
    wedge.verify()
    import compensation
    compensation.verify()
    import hall
    import regular_patch
    hall.verify()
    regular_patch.verify()
    import bridge
    bridge.verify()
    import drain
    drain.verify()
    import fork_check
    fork_check.verify()
    import pressure
    import cost_flow
    pressure.main()
    cost_flow.main()
    print("PASS: V12 directional pressure and signed overlap certificates")
    import fold_example
    for label, data in fold_example.CASES.items():
        fold_example.verify(label, *data)
    print("PASS: V13 diagonal fold losses on three ordinary boards")
    import layer
    layer.regression()
    print("PASS: V14 multiple sheets, transport and winding obstructions")
    import circuit_block
    circuit_block.verify()
    print("PASS: V15 sharp five-site circuit prices and two-site restoration")


if __name__ == "__main__":
    main()
