#!/usr/bin/env python3
"""Check an exported schedule from the embedding paper without any other files.

Usage: python3 -I -B -O verify_csv.py V U FILE.csv

The header is round,x,y,z. The integers 0,...,U-1 are marked.
Rows can be in any order. No theorem about attainable orders is assumed.
"""

import argparse
import csv
from pathlib import Path
import sys


def verify(v, u, path):
    if not (v >= 3 and 0 < u < v and v % 3 == 0 and v % 2 == 1):
        raise ValueError("invalid point or subsystem count")
    r = (v - 1) // 2
    n = v * r
    meeting = bytearray(n)
    pairs = bytearray(n)
    triples = inside = 0
    with path.open(encoding="ascii", newline="") as f:
        rows = csv.reader(f, strict=True)
        if next(rows, None) != ["round", "x", "y", "z"]:
            raise ValueError("header must be round,x,y,z")
        for line, row in enumerate(rows, 2):
            if len(row) != 4 or not all(i.isdecimal() for i in row):
                raise ValueError(f"line {line} needs four nonnegative integers")
            c, x, y, z = map(int, row)
            if c >= r or max(x, y, z) >= v:
                raise ValueError(f"line {line} has an out-of-range label")
            for p in (x, y, z):
                i = c * v + p
                if meeting[i]:
                    raise ValueError(f"line {line} repeats point {p} in round {c}")
                meeting[i] = 1
            marks = sum(p < u for p in (x, y, z))
            if marks == 2:
                raise ValueError(f"line {line} violates closure")
            inside += marks == 3
            triples += 1
            for a, b in ((x, y), (x, z), (y, z)):
                # For a<b the points below b have b consecutive slots.
                if a > b:
                    a, b = b, a
                i = b * (b - 1) // 2 + a
                if pairs[i]:
                    raise ValueError(f"line {line} repeats pair {(a,b)}")
                pairs[i] = 1
    if 0 in meeting:
        raise ValueError("some round omits a point")
    if 0 in pairs:
        raise ValueError("some pair is missing")
    if 6 * inside != u * (u - 1):
        raise ValueError("wrong number of marked pairs")
    return r, triples, n, inside


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("v", type=int)
    parser.add_argument("u", type=int)
    parser.add_argument("csv", type=Path)
    args = parser.parse_args()
    v, u = args.v, args.u
    r, t, n, i = verify(v, u, args.csv)
    print(f"PASS  v={v} u={u} rounds={r} triples={t} pairs={n} inner_triples={i}")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, csv.Error) as e:
        sys.exit(f"FAIL  {e}")
