#!/usr/bin/env python3
"""Evaluate a packed counting polynomial by two ordinary-integer formulas.

Z = sum(B**size over legal boards), B = 2**(n*n+1). The highest occupied
base-B position is the exact capacity. No max-plus or decision diagrams.
"""


def product_z(n):
    """Literal shifted product, deliberately limited to tiny examples."""
    if not 1 <= n <= 2:
        raise ValueError("direct expansion is restricted to n = 1, 2")
    m = n * n
    h = (m + 1) ** 2  # H = 2**h
    y, target = 1, 0
    for v in range(m):
        adj = [w for w in range(m) if w != v and
               max(abs(v % n - w % n), abs(v // n - w // n)) == 1]
        d, r = len(adj), 13**v
        target += d * r
        a = ((d + 1) // 2) * r + sum(13**w for w in adj)
        # Multiply by (1 + B H**a), then by the slack polynomial.
        y += y << (m + 1 + h * a)
        y = sum(y << (h * j * r) for j in range(d + 1))
    return (y >> (h * target)) & ((1 << h) - 1)


def matrix_z(n):
    """Compute Z by a row vector, n-2 sparse matrix products and a dot."""
    if n < 1:
        raise ValueError("the side must be positive")
    if n == 1:
        return 1 + (1 << 2)
    masks = range(1 << n)
    weight = [1 << ((n*n + 1) * x.bit_count()) for x in masks]
    windows = [(7 << i) >> 1 & ((1 << n) - 1) for i in range(n)]
    hits = [[(w & x).bit_count() for x in masks] for w in windows]

    def tests(b, width):
        # With centre included, occupied cells in area A allow (A+1)//2.
        return [(hits[i], (width * w.bit_count() + 1) // 2 - hits[i][b])
                for i, w in enumerate(windows) if b >> i & 1]

    # edge[b][c] tests an outer row b with sole neighbour c.
    edge = []
    for b in masks:
        limits = tests(b, 2)
        edge.append([all(hit[c] <= cap for hit, cap in limits) for c in masks])
    # The first row has been checked and weighted; the second is pending.
    vec = [[weight[a] if edge[a][b] else 0 for b in masks] for a in masks]
    if n > 2:
        # (a,b) -> (b,c) has entry weight[b] when c is in support[b][a].
        support = []
        for b in masks:
            limits = tests(b, 3)
            support.append([[c for c in masks
                             if all(hit[a] + hit[c] <= cap for hit, cap in limits)]
                            for a in masks])
        for _ in range(n - 2):
            nxt = [[0] * len(masks) for _ in masks]
            for a in masks:
                for b in masks:
                    if vec[a][b]:
                        value = vec[a][b] * weight[b]
                        row = nxt[b]
                        for c in support[b][a]:
                            row[c] += value
            vec = nxt
    return sum(vec[a][b] * weight[b] for a in masks for b in masks if edge[b][a])


def capacity(n, z):
    """Read the highest nonzero digit; coefficient bounds exclude carries."""
    return (z.bit_length() - 1) // (n*n + 1)


def certificate():
    expected = (1, 2, 6, 9, 15, 22, 28)
    for n, answer in enumerate(expected, 1):
        z = matrix_z(n)
        if capacity(n, z) != answer:
            raise AssertionError(f"matrix mismatch at n={n}")
        if n <= 2 and product_z(n) != z:
            raise AssertionError(f"packed integer mismatch at n={n}")
    return ("PASS: integer matrix P(1..7) = 1, 2, 6, 9, 15, 22, 28; "
            "direct product agrees on all digits for n=1,2.")


if __name__ == "__main__":
    print(certificate())
