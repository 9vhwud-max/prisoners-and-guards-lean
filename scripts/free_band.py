"""Independent replay of the free-band 66-unit test in BandFreeCert.

No external libraries. At a centre, all positions outside the nine offsets
are zero. Each predecessor bucket is a Python integer representing a bitset.
"""
from collections import defaultdict

from structure import table, require


def parts(d, word):
    counts = [0]*3
    for i in (-1, 0, 1):
        for j in (-1, 0, 1):
            x = max(d, 0)+i
            y = max(-d, 0)+j
            if -4 <= x-y <= 4:
                counts[1+min(x, y)] += word >> (x-y+4) & 1
    return counts


def masks():
    words = range(512)
    data = []
    for d in range(-4, 5):
        low, mid, high = zip(*(parts(d, a) for a in words))
        permits = [sum(1 << a for a in words if low[a] <= v) for v in range(6)]
        data.append((d+4, permits, mid, high))
    for b in words:
        allowed = [(1 << 512)-1]*512
        for bit, permits, mid, high in data:
            if b >> bit & 1:
                for c in words:
                    rem = 5-mid[b]-high[c]
                    allowed[c] &= permits[rem] if rem >= 0 else 0
        yield allowed


def verify():
    words = range(512)
    w = [2*a.bit_count() for a in words]
    values = table()
    gate = list(masks())
    for step in range(4):
        fresh = [[-1]*512 for _ in words]
        for b in words:
            by_score = defaultdict(int)
            for a in words:
                if values[a][b] >= 0:
                    by_score[values[a][b]+w[a]] |= 1 << a
            buckets = sorted(by_score.items(), reverse=True)
            for c, mask in enumerate(gate[b]):
                if not mask:
                    continue
                for z, pred in buckets:
                    if mask & pred:
                        fresh[b][c] = z
                        break
        values = fresh
    largest = max(max(row)+w[a] for a, row in enumerate(values))
    require(largest <= 66, "free-band bound")
    print("PASS: free-band maximum =", largest, "; overrun <=", largest-53)


if __name__ == "__main__":
    verify()
