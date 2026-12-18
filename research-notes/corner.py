#!/usr/bin/env python3
"""Local improvement of the unmodified v4 construction. Project root as cwd.
python -B research-notes/corner.py [even or odd side to draw]
"""
from pathlib import Path
import ast
import re
import sys

sys.path.insert(0, str(Path.cwd() / "scripts"))
import surplus

BEFORE = ("011111", "100000", "101001", "101111")
FLIP = ((0,0), (1,0), (3,0), (2,1), (3,1))


def ensure(test, message):
    if not test:
        raise AssertionError(message)


def improve(board):
    """Mutate an ordinary diagonal board, not an arbitrary optimum."""
    n = len(board)
    if n % 2:
        return
    # x,y point inward from the northeast and southwest corners.
    for ij in [lambda x, y: (n-1-x, y), lambda x, y: (x, n-1-y)]:
        for y in range(4):
            for x in range(6):
                i, j = ij(x,y)
                ensure(board[j][i] == int(BEFORE[y][x]), ("precondition",n,x,y))
        for x,y in FLIP:
            i,j = ij(x,y)
            board[j][i] ^= 1


def local():
    p = [list(map(int,s)) for s in BEFORE]
    old = sum(map(sum,p))
    for x,y in FLIP:
        p[y][x] ^= 1
    ensure(sum(map(sum,p)) == old+1, "gain")
    print("After, inward coordinates:", ["".join(map(str,row)) for row in p])
    for y in range(3):
        for x in range(5):
            if not p[y][x]:
                continue
            cells = [(x+i, y+j) for i in (-1,0,1) for j in (-1,0,1)
                     if (i or j) and x+i >= 0 and y+j >= 0]
            seen = sum(p[b][a] for a,b in cells)
            ensure(2*seen <= len(cells), ("local legality",x,y,seen))
            print("  occupied",(x,y),"sees",seen,"allowed",len(cells)//2)


def cores():
    text = Path("GuardStrips/DiagonalModel.lean").read_text(encoding="utf8")
    def read(name):
        s=text.split("def "+name+" : List (List Nat) :=",1)[1]
        return [ast.literal_eval(v) for v in re.findall(r"\[[0-9, ]+\]",s)[:20]]
    ordinary, embedded = read("ordinary"), read("embedded")
    offsets=[]
    for n in range(20,40):
        def decode(rows):
            ensure(len(rows)==n and all(0<=m<1<<n for m in rows), "mask width")
            return [[m>>x & 1 for x in range(n)] for m in rows]
        a,b=decode(ordinary[n-20]),decode(embedded[n-20])
        old=surplus.audit(a)
        ensure(surplus.audit(b,False)-old == (4 if n%2 else 8),"outer corrections")
        improve(a)
        fresh=surplus.audit(a)
        ensure(fresh-old == (0 if n%2 else 2), "gain on seed")
        offsets.append(3*n*n+n-5*fresh)
    ensure(max(offsets)==34,"worst remaining offset")
    print("New construction offsets, residues 0..19:",offsets)
    for n in range(20,102):
        a=surplus.board(n)
        improve(a)
        ensure(3*n*n+n-5*surplus.audit(a)==offsets[n%20],("full test",n))
    print("PASS: local certificate, 40 Lean seed lists, ordinary boards 20..101.")


if __name__=="__main__":
    if len(sys.argv)==1:
        local()
        cores()
    else:
        n=int(sys.argv[1])
        a=surplus.board(n)
        improve(a)
        count=surplus.audit(a)
        print("n =",n,"population =",count,"(construction, not necessarily optimal)")
        for row in a:
            print("".join(".#"[v] for v in row))
