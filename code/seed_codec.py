#!/usr/bin/env python3
"""Locate cyclic actions in the stored label order and emit short, readable certificates.

A record with p=1 is literal. Failure to find a particular labeling of a
cyclic action makes no claim about the full automorphism group.
"""

import argparse, lzma
from pathlib import Path
from produce import readbank
from expand_seeds import action, decode


def detect(u, C):
    v = 3 * len(C[0])
    # Infer a candidate permutation by aligning the first two rounds.
    P = [-1] * v
    for A, B in zip(C[0], C[1]):
        for x, y in zip(A, B):
            P[x] = y
    if sorted(P) != list(range(v)) or any((x < u) != (P[x] < u) for x in range(v)):
        return
    moved = [x for x in range(v) if P[x] != x]
    if not moved:
        return
    p = 1
    y = P[moved[0]]
    while y != moved[0]:
        p += 1
        y = P[y]
    if p % 2 == 0 or len(moved) % (2 * p):
        return
    f = v - len(moved)
    t = sum(P[x] == x for x in range(u))
    if (u - t) % p or f % 6 != 3:
        return
    if P != action(v, u, p, f, t):
        return
    return p, f, t


def short_rows(v, u, p, f, t, C):
    P = action(v, u, p, f, t)
    n = (v - f) // 2
    for j in range(0, n, p):
        yield "C", C[j]
    for row in C[n:]:
        data = []
        i = 0
        while i < len(row):
            T = row[i]
            data.append(T)
            i += 1 if all(P[x] in T for x in T) else p
        yield "F", data


def pack(v, u, C):
    p, f, t = detect(u, C) or (1, v, u)

    def line(key, row):
        return key + " " + " ".join(str(x) for T in row for x in T)

    data = [line(key, row) for key, row in short_rows(v, u, p, f, t, C)]
    header = f"K {v} {u} {p} {f} {t}"
    if decode(v, u, p, f, t, iter(data))[0] != C:
        raise ValueError(f"unverified action for {v},{u}")
    return header + "\n" + "\n".join(data) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out", type=Path, required=True, help="write an XZ-compressed text file"
    )
    args = parser.parse_args()
    with lzma.open(args.out, "xt", encoding="ascii", newline="\n", preset=6) as f:
        for v, u, C in readbank():
            f.write(pack(v, u, C))
    print("PASS  every short record decodes to the original resolution")


if __name__ == "__main__":
    main()
