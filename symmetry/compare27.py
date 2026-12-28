#!/usr/bin/env python3
"""Check all seven-point subsets of the order-27 example in Section 3 of
X. Song, Residual Resolvability and Fractional Class Covers in Steiner Triple
Systems of Order 27, https://hexagonmath.org/pdf/2612.00401v1
Also check the power-of-three construction at h = 3 from Causa, Fragapane,
Guardo and Gionfriddo, Section 4, doi:10.56082/annalsarscimath.2026.2.225.
Compare with the supplied order-27 construction, if given a CSV path.
These are independent implementations using the published formulas.
"""

import csv
import itertools
import math
from pathlib import Path
import sys


def require(condition, what):
    if not condition:
        raise ValueError(what)


def song():
    blocks = [(3 * i, 3 * i + 1, 3 * i + 2) for i in range(9)]
    for i, j, k in itertools.combinations(range(9), 3):
        if (i // 3 + j // 3 + k // 3) % 3 or (i + j + k) % 3:
            continue
        for x, y in itertools.product(range(3), repeat=2):
            blocks.append((3 * i + x, 3 * j + y, 3 * k + (x + y) % 3))
    return blocks


def power_three():
    blocks = []
    for step in range(1, 14):
        # q = 3^(i-1) for the group F_i containing this difference.
        q = 1
        while step % (3 * q) == 0:
            q *= 3
        centers = [u for u in range(27) if u % (3 * q) < q]
        group = [((u - step) % 27, u, (u + step) % 27) for u in centers]
        require(sorted(x for triple in group for x in triple) == list(range(27)), "round")
        blocks.extend(group)
    for modulus in (3, 9):
        for triple in blocks:
            require(len({x % modulus for x in triple}) != 2, "closure")
    require(len(blocks) == 13 * 9, "round count")
    return blocks


def test(title, triples):
    third = {}
    require(len(triples) == 117, "block count")
    for row in triples:
        require(len(set(row)) == 3 and 0 <= min(row) <= max(row) < 27, "invalid triple")
        for a, b, c in itertools.permutations(row):
            require((a, b) not in third, "duplicate pair")
            third[a, b] = c
    require(len(third) == 27 * 26, "missing pair")
    tested = 0
    hits = []
    for U in itertools.combinations(range(27), 7):
        tested += 1
        if all(third[x, y] in U for x, y in itertools.combinations(U, 2)):
            hits.append(U)
    require(tested == math.comb(27, 7), "incomplete enumeration")
    print(f"{title} | 351 pairs | {tested:,} subsets | {len(hits)} Fano subsystems")
    return hits


if __name__ == "__main__":
    require(not test("Song, Section 3", song()), "unexpected seven-point subsystem")
    require(not test("Causa et al., Section 4", power_three()), "unexpected Fano plane")
    if len(sys.argv) > 1:
        with Path(sys.argv[1]).open(newline="", encoding="ascii") as f:
            rows = [tuple(int(r[c]) for c in "xyz") for r in csv.DictReader(f)]
        matches = test("Accompanying schedule", rows)
        require(tuple(range(7)) in matches, "missing marked subsystem")
        print("PASS  points 0 through 6 are closed in the accompanying schedule")
