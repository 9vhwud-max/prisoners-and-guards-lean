#!/usr/bin/env python3
"""Recheck the directional pressure certificate with integer arithmetic.

Run python scripts/pressure.py from anywhere. No optimizer or Lean runtime
is required. Each horizontal face is keyed by the four *columns*, with the
top bit least significant. A vertical face is keyed by its four rows.
"""
from collections import defaultdict
from itertools import product
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1] / "GuardStrips"
M, K = 15428, 2436
LOW = 52


def require(test, label):
    if not test:
        raise ValueError(label)


def fields():
    text = (ROOT / "PressureData.lean").read_text(encoding="utf8")
    for name, val in (("M", M), ("K", K), ("width", 15)):
        require(f"def {name} : Nat := {val}\n" in text, name)
    out = {}
    for word in re.findall(r"0x[0-9a-f]+", text):
        w = int(word, 16)
        key = tuple((w >> (5*i)) & 31 for i in range(4))
        require(key not in out and w < 1 << 80, word)
        vals = [(w >> (20 + 15*i)) & 32767 for i in range(4)]
        out[key] = tuple(x if x < 16384 else x - 32768 for x in vals)
        require(max(map(abs, out[key])) <= M, key)
    require(len(out) == 1217, "sparse support")
    print(f"{len(out)} packed keys, {sum(x != 0 for v in out.values() for x in v)}"
          f" nonzero components; M={M}, K={K}")
    anchors = 0
    for a, c, d in product((10, 21), range(32), range(32)):
        if all(not (c >> i & 1) or
               sum((v & (7 << i >> 1)).bit_count() for v in (c, d)) <= 3
               for i in range(5)):
            key = a, a, c, d
            x, *rest = out.get(key, (0, 0, 0, 0))
            out[key] = (max(K, x), *rest)
            anchors += 1
    print(anchors, "HH edge keys")
    return defaultdict(lambda: (0, 0, 0, 0), out)


def potential(name, size):
    text = (ROOT / "RigidTables.lean").read_text(encoding="utf8")
    pattern = rf"^def {name} : Nat := 0x([0-9a-fA-F]+)$"
    word, = re.findall(pattern, text, re.M)
    data = int(word, 16).to_bytes(9*size//8, "little")
    return [(int.from_bytes(data[i//8:i//8+2], "little") >> (i%8)) & 511
            for i in range(0, 9*size, 9)]


def low_tiles():
    f, g = potential("ftab", 65536), potential("gtab", 32768)
    rev = [int(f"{i:05b}"[::-1], 2) for i in range(32)]

    def slack(a, b, c, d):
        x = (c%16) + 16*(d%16) + 256*(a%16) + 4096*(b%16)
        y = (c//2) + 16*(d//2) + 256*(a//2) + 4096*(b//2)
        return (624 - 52*(a.bit_count()+b.bit_count()+c.bit_count()+d.bit_count())
                + f[y] - f[x] + g[d+32*b+1024*c] - g[c+32*a+1024*b])

    def valid(a, b, c):
        return all(not (b >> i & 1) or
                   sum((v & (7 << i >> 1)).bit_count() for v in (a, b, c)) <= 5
                   for i in range(5))

    rows = range(32)
    legal = {t for t in product(rows, repeat=3) if valid(*t)}
    small = {}
    for a, b, c in legal:
        if (0, a, b) not in legal:
            continue
        for d in rows:
            if (b, c, d) not in legal or (c, d, 0) not in legal:
                continue
            i, j, k, l = rev[a], rev[b], rev[c], rev[d]
            s = (slack(a, b, c, d), slack(d, c, b, a),
                 slack(i, j, k, l), slack(l, k, j, i))
            require(min(s) >= 0, (a, b, c, d))
            if sum(s) < LOW:
                small[a, b, c, d] = sum(s)
    return small


def main():
    table, small = fields(), low_tiles()
    require(4*M <= 3857*LOW and 6*M <= 1798*LOW, "large cost bound")
    tested = zero = max_a = max_b = 0
    bot = defaultdict(list)
    for tile in small:
        bot[tile[:3]].append(tile)
    for t in small:
        for b in bot[t[1:]]:
            word = (*t, b[-1])
            cols = tuple(sum((x >> j & 1) << i for i, x in enumerate(word))
                         for j in range(5))
            l, r = cols[:-1], cols[1:]
            if l not in small or r not in small:
                continue
            w = small[t] + small[b] + small[l] + small[r]
            a = abs(table[r][0] - table[l][0] + table[b][1] - table[t][1])
            d = table[r][2] - table[l][2] + table[b][3] - table[t][3]
            z = table[l][0] + table[t][0] - d
            require(a <= 3857*w and z <= 1798*w, (word, w, a, z))
            tested += 1
            zero += w == 0
            if w:
                max_a = max(max_a, (a+w-1)//w)
                max_b = max(max_b, (z+w-1)//w)
    require((zero, max_a, max_b) == (3397, 3857, 1798), "extrema")
    print(f"{len(small)} low-cost tiles, {tested} transitions, {zero} zero-cost")
    print(f"PASS: absolute divergence <= {max_a}*cost; trace excess <= {max_b}*cost")


if __name__ == "__main__":
    main()
