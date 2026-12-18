#!/usr/bin/env python3
"""Recreate the two packed natural-number literals used by Rigid.lean.

Usage: python scripts/rigid_tables.py SOURCE [DEST]
SOURCE may be a checked-out LatticeDensity/Check4/Table.lean, or --fetch.
Only the original notice and the ftab and gtab definitions are used.
The input is never executed.
"""
import hashlib
from pathlib import Path
import re
import sys
from urllib.request import urlopen

URL = ("https://raw.githubusercontent.com/joelcanary/lattice-density-lean/"
       "adc1d13eaa5744517a582f0ea95fdc5073bdd54b/LatticeDensity/Check4/Table.lean")
SHA = "fd29adfcf8f2d1f8d4296cb4b0b1e126919e608fb491771ac749f37a5b9c1d3e"


def main():
    if len(sys.argv) not in [2, 3]:
        raise SystemExit("usage: rigid_tables.py SOURCE|--fetch [DEST]")
    raw = urlopen(URL, timeout=60).read() if sys.argv[1] == "--fetch" else Path(sys.argv[1]).read_bytes()
    raw = raw.replace(b"\r\n", b"\n")
    if hashlib.sha256(raw).hexdigest() != SHA:
        raise ValueError("source SHA-256 mismatch")
    source = raw.decode("utf8")
    dest = Path(sys.argv[2]) if len(sys.argv)==3 else Path("GuardStrips/RigidTables.lean")
    header = source.split("-/", 1)[0] + "-/"
    parts = [header,
             "/-! Modified: only packed potentials, new namespace, no source proofs.\n"
             "Rebuild with scripts/rigid_tables.py --fetch.\n"
             "Source: " + URL + "\n"
             "SHA-256 (LF): " + SHA + "\n-/",
             "namespace GuardStrips.Rigid"]
    for name in ["ftab", "gtab"]:
        row, = re.findall(r"^def "+name+r" : Nat := 0x[0-9a-fA-F]+$", source, flags=re.M)
        parts.append(row)
    parts.append("end GuardStrips.Rigid\n")
    dest.write_bytes("\n\n".join(parts).encode("utf8"))
    print("Packed potentials:", dest, dest.stat().st_size, "bytes")


if __name__ == "__main__":
    main()
