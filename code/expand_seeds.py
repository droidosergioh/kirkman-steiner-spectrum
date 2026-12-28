#!/usr/bin/env python3
"""Expand and check the direct orders of the Kirkman embedding theorem.

This file stands alone. Use --source to select the plain text or XZ file.
With --case V U it checks one record. Add --export to write that CSV.
With no case selection it checks every design, including the digest of
the expanded, uncompressed stream. See the format notes in SEARCH.md.
"""

import argparse
import csv
import hashlib
from collections import Counter
import itertools
import lzma
from pathlib import Path
import struct
import sys

ROOT = Path(__file__).resolve().parent
DIGEST = "84e72a65ad155b6c3302efca18dad7ce246ee4a86c93d5cfc1f111753338b59c"


def need(ok, message):
    if not ok:
        raise ValueError(message)


def action(v, u, p, f, t):
    n = v - f
    a = u - t
    need(
        0 <= a <= n and 0 <= t <= f <= v and p >= 1 and p % 2 == 1 and f % 6 == 3,
        "action parameters",
    )
    need(n % (2 * p) == a % p == 0 and (p > 1 or f == v), "orbit lengths")

    def image(x):
        start, length = (0, a) if x < u else (u, n - a)
        if x >= start + length:
            return x
        return x - p + 1 if (x - start) % p == p - 1 else x + 1

    return [image(x) for x in range(v)]


def readrow(lines, mode, v):
    row = next(lines).split()
    need(row[0] == mode and len(row) > 1 and (len(row) - 1) % 3 == 0, "record shape")
    labels = list(map(int, row[1:]))
    need(min(labels) >= 0 and max(labels) < v, "point out of range")
    return list(zip(labels[0::3], labels[1::3], labels[2::3]))


def decode(v, u, p, f, t, lines):
    P = action(v, u, p, f, t)

    def shift(T):
        x, y, z = T
        return P[x], P[y], P[z]

    # One representative round generates p rounds.
    C = []
    reps = 0
    for _ in range((v - f) // (2 * p)):
        row = readrow(lines, "C", v)
        reps += len(row)
        C.append(row)
        for j in range(1, p):
            row = [shift(T) for T in row]
            C.append(row)
    # A fixed round contains full triple orbits and possibly invariant triples.
    for _ in range(f // 2):
        seeds = readrow(lines, "F", v)
        reps += len(seeds)
        row = []
        for T in seeds:
            row.append(T)
            if set(T) != set(shift(T)):
                for j in range(1, p):
                    T = shift(T)
                    row.append(T)
        C.append(row)
    return C, reps


def check(v, u, C):
    need(v % 6 == 3 and 0 < u < v and len(C) == v // 2, "invalid orders or round count")
    pairs = set()
    for c, row in enumerate(C):
        need(sorted(x for T in row for x in T) == list(range(v)), f"bad round {c}")
        for T in row:
            need(sum(x < u for x in T) != 2, "two marked points")
            pairs.update(itertools.combinations(sorted(T), 2))
    # Exactly v(v-1)/2 pair positions. All must differ, so all pairs occur.
    need(len(pairs) == v * (v - 1) // 2, "missing or repeated pair")


def binary(v, u, C):
    yield struct.pack("<HH", v, u)
    fmt = struct.Struct(f"<{v}" + ("B" if v <= 255 else "H"))
    for row in C:
        yield fmt.pack(*(x for T in row for x in T))


def records(path, case):
    opener = lzma.open if path.suffix == ".xz" else open
    with opener(path, "rt", encoding="ascii") as f:
        for line in f:
            s = line.split()
            need(len(s) == 6 and s[0] == "K", "record header")
            v, u, p, h, t = map(int, s[1:])
            if case and (v, u) != case:
                need(v % 6 == h % 6 == 3 and v >= h > 0 and p > 0, "header")
                for i in range((v - h) // (2 * p) + h // 2):
                    next(f)
                continue
            C, reps = decode(v, u, p, h, t, f)
            yield v, u, C, p, h, t, reps


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    default = ROOT / "seeds.txt.xz"
    if not default.exists():
        default = ROOT.parent / "data" / "seeds.txt.xz"
    cli.add_argument("--source", type=Path, default=default, help="seed file, plain text or XZ")
    cli.add_argument("--case", nargs=2, type=int, metavar=("V", "U"))
    cli.add_argument("--export", type=Path, help="with --case, write the schedule as CSV")
    cli.add_argument("--compare", type=Path, help="compare all decoded bytes to systems.xz")
    args = cli.parse_args()
    if args.export and not args.case:
        cli.error("--export requires --case")
    if args.compare and args.case:
        cli.error("--compare checks all records")
    wanted = tuple(args.case or ())
    seen = set()
    counts = Counter()
    reps = total = 0
    dig = hashlib.sha256()
    other = lzma.open(args.compare) if args.compare else None
    try:
        for v, u, C, p, f, t, k in records(args.source, wanted):
            need((v, u) not in seen, "duplicate record")
            seen.add((v, u))
            check(v, u, C)
            for raw in binary(v, u, C):
                dig.update(raw)
                if other:
                    need(other.read(len(raw)) == raw, f"stream mismatch at {v},{u}")
            reps += k
            counts[p] += 1
            total += v * (v - 1) // 2
            if wanted:
                print(
                    f"PASS  v={v} u={u} cyclic_order={p} fixed={f} fixed_marks={t} representatives={k}"
                )
                if args.export:
                    with args.export.open("w", encoding="ascii", newline="") as z:
                        w = csv.writer(z, lineterminator="\n")
                        w.writerow(["round", "x", "y", "z"])
                        w.writerows((c, *T) for c, row in enumerate(C) for T in row)
        if other:
            need(other.read(1) == b"", "trailing bytes in systems.xz")
    finally:
        if other:
            other.close()
    if wanted:
        need(seen == {wanted}, "this pair is not a direct input")
    else:
        print("order distribution  " + "  ".join(f"{p}={n}" for p, n in sorted(counts.items())))
        print(
            f"PASS  systems={len(seen)}  representatives={reps}  triples={total//3}  pairs={total}"
        )
        need(len(seen) == 563 and total == 11711352, "incomplete stream")
        need(dig.hexdigest() == DIGEST, "expanded data digest")
        print("PASS  expanded SHA-256 " + dig.hexdigest())
        if other:
            print("PASS  byte-for-byte match to decompressed systems.xz")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RuntimeError, IndexError, EOFError) as exc:
        sys.exit(f"FAIL  {exc}")
