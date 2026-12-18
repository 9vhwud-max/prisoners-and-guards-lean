#!/usr/bin/env python3
"""Exact integer certificate for the six-row multiplicity formula.

Run: python scripts/count_six.py
The optimum is counted on labelled cells, not up to reflection.
"""

from itertools import product

from verify import advance, check, direct_column, finish, transitions


def formula(n):
    k, r = divmod(n, 3)
    if k < 3:
        raise ValueError("the formula starts at width 9")
    if r == 0:
        return 2**k
    if r == 1:
        return 2**(k - 2) * (9 * k**2 + 31 * k + 32)
    return 2**k * (3 * k + 4)


def main():
    height, last = 6, 25
    # Even the number of all binary boards is below this cap at every step,
    # so the shared routines compute exact counts, without saturation.
    cap = 2**(height * last) + 1
    left, edges = transitions(height)
    vec = {s: (sum(map(int.bit_count, s)), 1) for s in left}
    vectors, counts = {}, {}
    for n in range(2, last + 1):
        if n > 2:
            vec = advance(vec, edges, cap)
        vectors[n] = vec
        score, counts[n] = finish(vec, left, cap)
        if n >= 6:
            check(score == 11 * n // 3, ("score", n))

    # This full score equality forces the sets of maximizing predecessor
    # edges and maximizing terminal states to repeat every three widths.
    states = vectors[10].keys()
    check(all(vectors[n].keys() == states for n in range(10, last + 1)),
          "reachable support changed")
    for n in range(10, last - 2):
        for s in states:
            check(vectors[n + 3][s][0] == vectors[n][s][0] + 11, ("score shift", n, s))
    print(f"Score shift: 10 -> 13, gain 11, {len(states)} reachable states.")

    # Y_n is the vector of exact optimal prefix counts, E shifts width by 3.
    # For n >= 10, Y_(n+1) = M_n Y_n with M_(n+3) = M_n. Thus the vector
    # identity (E - 2)^3 Y_16 = 0 propagates one width at a time. Applying
    # the periodic terminal functional gives the same scalar recurrence.
    for s in states:
        a, b, c, d = (vectors[n][s][1] for n in (16, 19, 22, 25))
        check(d - 6 * c + 12 * b - 8 * a == 0, ("count recurrence", s))
    print("Vector identity: Y_25 - 6 Y_22 + 12 Y_19 - 8 Y_16 = 0.")

    # Each closed form is 2^k times a polynomial in k of degree at most two.
    # The nine widths 16..24 seed all three scalar recurrences. Check also
    # the earlier cases and the first width predicted by the recurrence.
    for n in range(6, last + 1):
        expected = (8, 130, 44)[n - 6] if n < 9 else formula(n)
        check(counts[n] == expected, ("exact count", n, counts[n], expected))
    print("width:count")
    for k in range(2, last // 3 + 1):
        print("  " + " ".join(f"{n}:{counts[n]}" for n in range(3 * k, 3 * k + 3) if n <= last))
    print("PASS: score shift, vector recurrence and all six-row counts for widths 6..25.")

    # Separate check of the block description in the range already counted.
    for k in range(3, 9):
        boards = {tuple(c for b in word for c in (45, b, 45))
                  for word in product((37, 41), repeat=k)}
        check(len(boards) == counts[3*k], ("block count", k))
        for board in boards:
            check(sum(map(int.bit_count, board)) == 11*k, ("block score", k))
            check(all(direct_column(height, board, j) for j in range(3*k)),
                  ("invalid block word", k, board))
    print("PASS: every block word for k=3..8 is distinct, valid and optimal.")


if __name__ == "__main__":
    main()
