#!/usr/bin/env python3
"""Check a rigidity obstruction for periodic strips using a public certificate.

Input: original Apache-2.0 LatticeDensity/Check4/Table.lean of J. Cruz
Cabrera. This verifier reads only the public natural-number tables ftab,
gtab, and computes legality independently. No Lean or optimization solver
required; Python 3.10+. Run with the source file next to this script:
  python strip_rigidity.py
or fetch the pinned source directly:
  python strip_rigidity.py --fetch

Claim: a doubly periodic subset of Z^2 with occupied degree <= 4,
density 3/5 and two consecutive identical alternating rows has all its
positive vertical periods divisible by five. See argument in NOTE.txt.
"""
import argparse
import hashlib
from itertools import product
from pathlib import Path
import re
from urllib.request import urlopen

URL = ("https://raw.githubusercontent.com/joelcanary/lattice-density-lean/"
       "adc1d13eaa5744517a582f0ea95fdc5073bdd54b/LatticeDensity/Check4/Table.lean")
SHA = "fd29adfcf8f2d1f8d4296cb4b0b1e126919e608fb491771ac749f37a5b9c1d3e"

def require(cond, problem):
    if not cond:
        raise ValueError(problem)

def table(text, name, count):
    """Read packed base-512 digits using hexadecimal notation."""
    n = int(re.search(r"def " + name + r" : Nat := (0x[0-9a-fA-F]+)", text)[1], 16)
    data = n.to_bytes(9*count//8, "little")
    def word(i):
        start = 9*i // 8
        return (int.from_bytes(data[start:start+2], "little") >> (9*i % 8)) % 512
    return [word(i) for i in range(count)]

def finite_test(text):
    f = table(text, "ftab", 16**4)
    g = table(text, "gtab", 32**3)
    # These digit orderings follow fC/fv and gC/gv in the source.
    def F(x,y,z,w):
        return f[(x+16*y)*256+(z+16*w)]
    def G(x,y,z):
        return g[(x+32*y)*32+z]
    pc = [i.bit_count() for i in range(32)]
    def residual(x,y,z,w):
        left  = F(x%16,y%16,z%16,w%16)
        right = F(x//2,y//2,z//2,w//2)
        return (624 - 52*(pc[x]+pc[y]+pc[z]+pc[w])
                + right - left + G(y,z,w) - G(x,y,z))

    # Independently enumerate legal 4x5 windows. At an occupied centre,
    # its intersection with the 3x3 window contains <=5 occupied cells
    # INCLUDING the centre, even on the cut boundary. This is a relaxed
    # window test for an infinite board, not the ordinary edge threshold.
    rows = range(32)
    def row_ok(a,b,c):
        for i in range(5):
            if b & (1<<i):
                mask = (7<<i)>>1
                if pc[a&mask]+pc[b&mask]+pc[c&mask]>5:
                    return False
        return True
    ok = {(a,b,c) for a,b,c in product(rows,repeat=3) if row_ok(a,b,c)}
    eq = set()
    count = 0
    for x,y,z,w in product(rows,repeat=4):
        if ((0,x,y) in ok and (x,y,z) in ok and
                (y,z,w) in ok and (z,w,0) in ok):
            count += 1
            r = residual(x,y,z,w)
            require(r>=0, ("inequality violated",x,y,z,w,r))
            if r==0:
                eq.add((x,y,z,w))
    require(count==535494, ("unexpected number of legal windows",count))
    print("legal 4x5 windows:",count,"  zero residual:",len(eq))

    radii = []
    def horizontal(states):
        # Keep only windows that admit both left and right overlaps of
        # four columns, iterating until stable. This is a necessary test.
        def prefix(p):
            return tuple(v%16 for v in p)
        def suffix(p):
            return tuple(v//2 for v in p)
        radius=0
        before=len(states)
        while True:
            L = {prefix(p) for p in states}
            R = {suffix(p) for p in states}
            nxt = {p for p in states if prefix(p) in R and suffix(p) in L}
            if nxt == states:
                radii.append(radius)
                print('trim',before,'to',len(states),'in',radius)
                return states
            states = nxt
            radius+=1
    def down(states):
        return horizontal({(y,z,w,v) for x,y,z,w in states for v in rows
                           if (y,z,w,v) in eq})
    initial = horizontal({p for p in eq if p[0]==p[1] and p[0] in (10,21)})
    trace = [initial]
    for _ in range(7):
        trace.append(down(trace[-1]))
    print("k, |S_k|, |S_k intersect S_0|")
    for k,t in enumerate(trace):
        print(k,len(t),len(t&initial))
    require([len(t) for t in trace]==[10,10,51,16,31,16,16,51], "size mismatch")
    require(trace[7]==trace[2], "not a 5-step loop")
    require(radii==[2,3,2,4,3,3,3,2], "unexpected horizontal trim radii")
    require([k for k,t in enumerate(trace) if t&initial]==[0,5], "return mismatch")
    print("PASS: S7=S2; only multiples of 5 can return to S0.")
    # When equality holds for a strip we may change both inserted
    # alternating rows to their opposite phase. All other rows persist.
    common = horizontal({(a,b) for a,b in product(rows,repeat=2)
                         if (10,10,a,b) in eq and (21,21,a,b) in eq})
    require(common == {(31,0)}, ("top rows", common))
    top = {(m,m,31,0) for m in (10,21)}
    three = down(down(down(top)))
    require(three == {(0,31,m,m) for m in (10,21)}, ("third shift", three))
    print("PASS: first two rows", sorted(common), "three steps down", sorted(three))

if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch",action="store_true")
    parser.add_argument("--table",type=Path,default=Path(__file__).with_name("Table.lean"))
    args=parser.parse_args()
    raw = urlopen(URL,timeout=30).read() if args.fetch else args.table.read_bytes()
    raw = raw.replace(b"\r\n",b"\n")
    require(hashlib.sha256(raw).hexdigest()==SHA, "unexpected external certificate")
    print(URL)
    print("LF SHA-256:",SHA)
    finite_test(raw.decode("utf-8"))
