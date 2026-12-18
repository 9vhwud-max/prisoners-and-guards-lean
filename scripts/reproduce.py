#!/usr/bin/env python3
"""Regenerate the text upper certificate, verify it, and compare the archive.

Usage: python scripts/reproduce.py ./square ./check 15 [16 17 ...]
For a pre-existing file: python scripts/reproduce.py - ./check 15 --dir certs
Certificates are saved as p15.txt etc. if --dir is supplied.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def run(solver, checker, n, reference, folder):
    cert = folder / f"p{n}.txt"
    row = reference[str(n)]
    if solver:
        subprocess.run([solver, str(n), str(cert)], check=True)
    subprocess.run([checker, str(cert), str(n), str(row["P"])], check=True)
    data = cert.read_bytes().replace(b"\r\n", b"\n")
    if sha256(data).hexdigest() != row["sha256_lf"]:
        raise ValueError(f"n={n}: mathematically accepted but different certificate")
    masks = [int(x) for x in data.split(b"\n", n+1)[1:n+1]]
    board = ["".join("#" if m >> j & 1 else "." for j in range(n)) for m in masks]
    if board != row["board"]:
        raise ValueError(f"witness mismatch at n={n}")
    print(f"n={n}: witness, upper bound and SHA-256 match", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("solver", help="executable, or - to use existing certificates")
    p.add_argument("checker", type=Path)
    p.add_argument("sides", nargs="+", type=int)
    p.add_argument("--dir", type=Path)
    args = p.parse_args()
    if args.solver == "-" and args.dir is None:
        p.error("specify --dir with an existing certificate")
    records = Path(__file__).resolve().parents[1] / "data" / "square-results.json"
    reference = json.loads(records.read_text(encoding="utf8"))
    checker = args.checker.resolve(strict=True)
    solver = None if args.solver == "-" else Path(args.solver).resolve(strict=True)
    with TemporaryDirectory() as tmp:
        folder = args.dir or Path(tmp)
        folder.mkdir(parents=True, exist_ok=True)
        for n in args.sides:
            run(solver, checker, n, reference, folder)


if __name__ == "__main__":
    main()
