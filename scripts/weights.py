#!/usr/bin/env python3
"""Independent integer check of the six local inequalities for side 7.

The letters in one 3x3 window are a d g / b e h / c f i.
Each line below is (offset, conditions, bound, linear terms, quadratic terms).
"""
from collections import Counter
from itertools import product
from math import prod

WEIGHTS = [
    ("00", "ABDE", 692, [240,240,66,226,226,54,106,80,0],
     "14dh 14eh 12fh -40gh"),
    ("01", "BE", 56, [14,28,14,14,54,12,0,0,0],
     "-14ae -26be -14ce 2cf -14de -12ef"),
    ("02", "BE", 678, [140,226,140,86,58,130,108,140,64],
     "40ad 14bd -2be 26cf 56de -24df -16dh 26ef 50eg 34eh 50ei -16fh -76gh -32gi -32hi"),
    ("11", "E", 36, [0,24,0,24,0,24,0,24,0],
     "-12bd -12bf -12bh -12df -12dh -12fh"),
    ("12", "E", 220, [0,170,28,30,-24,38,40,50,0],
     "-24ab 24ac 42ae -46bc -52bd -34be -48bf 14ce 24ci 36de 6dg 16di 32ef "
     "18eg 20eh 14ei 2fg -4fh 12fi -40gh -6hi"),
    ("22", "E", 52, [0,22,0,8,10,0,0,6,0],
     "2ab 9ac 7ad 7ag -5ah -11bd -4bf -2bg -7bi -2cd 2cf 9ci 7de 2dg -2dh -2di "
     "11ef 8eh 4ei -3fh 5fi 4gh 7gi"),
]


def allowed(z, tests):
    a,b,c,d,e,f,g,h,i = z
    conditions = {
        "A": not a or b+d+e <= 1,
        "B": not b or a+c+d+e+f <= 2,
        "D": not d or a+b+e+g+h <= 2,
        "E": not e or a+b+c+d+f+g+h+i <= 4,
    }
    return all(conditions[t] for t in tests)


def transform(x, y, swap, mirror_x, mirror_y):
    if swap:
        x, y = y, x
    return (6-x if mirror_x else x, 6-y if mirror_y else y)


def certificate():
    coeff = Counter()
    rhs = 0
    for offset, tests, limit, linear, quadratic in WEIGHTS:
        x, y = map(int, offset)
        terms = [(k, (i,)) for i, k in enumerate(linear)]
        for token in quadratic.split():
            terms.append((int(token[:-2]), tuple(ord(c)-ord("a") for c in token[-2:])))
        values = [sum(k * prod(z[i] for i in indices) for k, indices in terms)
                  for z in product(range(2), repeat=9) if allowed(z, tests)]
        if max(values) > limit:
            raise AssertionError((offset, max(values), limit))
        print(f"{offset}: {len(values)} allowed, local maximum {max(values)} <= {limit}")
        for action in product(range(2), repeat=3):
            rhs += limit
            for k, indices in terms:
                key = tuple(sorted(transform(x+i//3, y+i%3, *action) for i in indices))
                coeff[key] += k
    wanted = {((x,y),): 480 for x in range(7) for y in range(7)}
    if {p: k for p, k in coeff.items() if k} != wanted or rhs != 13872:
        raise AssertionError("coefficient cancellation failed")
    print("PASS: 6*512 assignments, 8 symmetries, 49 coefficients = 480; mixed terms cancel.")
    print(f"480 P(7,7) <= {rhs}, hence P(7,7) <= {rhs//480}. Sharp constant: 7/5.")


if __name__ == "__main__":
    certificate()
