"""Generate the mixed free/compatible diagonal potential using the V5 stencil."""
from pathlib import Path
import re
import sys
import band_potential as bp


def free(t,d,a,phase):
    return (a >> (d+4)) & 1 if abs(d)<=4 else 0


def table():
    original = Path("GuardStrips/BandData.lean").read_text(encoding="utf8")
    v = [list(bytes.fromhex(x)[::-1]) for x in re.findall(r"0x([a-f0-9]+)",original)]
    old = bp.cell
    bp.cell = free
    try:
        relaxed = list(bp.gate(1,0))
    finally:
        bp.cell = old
    for iteration in range(12):
        q = [row[:] for row in v]
        for mode in range(5):
            u = v
            for t in range(1,6):
                u = bp.step(u, relaxed if mode == 4 else bp.gate(t, mode))
            limit = 60 if mode == 4 else 53
            q = [[max(x,y-limit) for x,y in zip(r,s)] for r,s in zip(q,u)]
        change = sum(a!=b for r,s in zip(q,v) for a,b in zip(r,s))
        print(iteration+1,max(map(max,q)),change,flush=True)
        if not change:
            return q
        v = q
    raise RuntimeError("potential did not stabilize")


def write(v, dest):
    rows=["0x"+"".join(format(x,"x") for x in reversed(row)) for row in v]
    text="-- Mixed free / compatible potentials; checked independently in Lean.\n"
    text+="namespace GuardStrips.Band.Flux\n\ndef packed : Array Nat := #[\n  "
    text+=",\n  ".join(rows)+"\n]\n\nend GuardStrips.Band.Flux\n"
    dest.write_bytes(text.encode("ascii"))


if __name__=="__main__":
    write(table(), Path(sys.argv[1] if len(sys.argv)>1 else "GuardStrips/FluxData.lean"))
