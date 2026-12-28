#!/usr/bin/env python3
"""Check the finite reduction by deleting orders one at a time.

Standalone check of the integer calculation in the embedding paper.
Uses no construction, certificate generator or Lean code. With no arguments
it reads the two numerical indices. The separate paper_check.py instead
calls verify() with the data extracted from the printed PDF.
"""

from csv import DictReader
from itertools import combinations, product
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CORES = {4, 5, 7, 8, 9, 11, 12, 13, 14, 17, 23, 25}


def require(condition, what):
    if not condition:
        raise ValueError(what)


def grid(q):
    """First five coordinates of the grids used for the masks, in the paper's order."""
    for x, y in product(range(q), repeat=2):
        if q in (4, 8):
            # In F2[z], multiplication by z is a left shift, then reduction.
            zy = 2 * y
            if zy >= q:
                zy ^= {4: 7, 8: 11}[q]
            yield (x, y, x ^ y, x ^ zy, x ^ y ^ zy)
        elif q == 9:
            a, b = x % 3, x // 3
            c, d = y % 3, y // 3

            def add(i, j):
                return (a + i) % 3 + 3 * ((b + j) % 3)

            yield (x, y, add(c, d), add(-c, -d), add(-d, c))
        else:
            require(q in (5, 7), "mask grid order")
            yield (x, y, (x + y) % q, (x + 2 * y) % q, (x + 3 * y) % q)


def maskcheck(patterns):
    count = 0
    for q, k, *tail in patterns:
        masks = tail[:5]
        require(len(tail) == 7 and all(0 <= a < 2**q for a in masks), "mask width")
        require(sum(a.bit_count() for a in masks) == k, "mask total")
        require(masks[-1].bit_count() == tail[5] and tail[6] == 0, "printed r or N2")
        rows = list(grid(q))
        for i, j in combinations(range(5), 2):
            require(len({(r[i], r[j]) for r in rows}) == q * q, "bad projection")
        for r in rows:
            require(sum((m >> x) & 1 for m, x in zip(masks, r)) != 2, f"two marks at {q,k,r}")
            count += 1
    require(len(set(patterns)) == len(patterns) == 21 and count == 936, "mask count")
    print(f"PASS  masks={len(patterns)}  rows={count}  rows_with_two_marks=0")


def more(q, k, drop):
    """Additional integer rules D5, J, D6, T6."""
    six = gcd(q, 6) == 1 or q in (8, 9, 12, 14, 15, 27)
    r = k - 4 * q
    if 0 <= r <= q:
        for j in range(q - r + 1):
            # j cells can each take weight four or five.
            for fives in range(j + 1):
                drop(20 * q + 5 * r + 4 * j + fives)
            if six:
                for i in range(q + 1):
                    drop(12 * q + 3 * (r + j) + 2 * i)
        if q in CORES:
            for y in range(2 * r, 3 * q + 1):
                for h in (0, 2):
                    drop(24 * q + 3 * y + h)
    if 3 * q <= k <= 4 * q and q in (4, 5, 8):
        for y in range(q, 3 * q + 1):
            drop(24 * q + 3 * y)
            if y in (5, 8, 14):
                drop(24 * q + 3 * y + 2)


def uncovered(k, delta, patterns):
    L, U = 2 * k + delta, 6 * k + 62
    remainder = set(range(L, U + 1))
    if (k, delta) == (1, 0):
        return set()
    drop = remainder.discard
    drop(L)
    for n in range(L, U // 3 + 1):
        drop(3 * n + 1)
    for q in range(4, U // 5 + 1):
        if gcd(q, 6) != 1 and q not in (4, 8, 9, 12, 14, 15, 20, 27):
            continue
        six = q not in (4, 20)
        eta = q // 2 if q % 2 else 1
        for m in tuple(remainder):
            if 3 * q <= k <= 4 * q and (
                9 * q + delta <= m <= 11 * q + delta
                or 12 * q <= m <= 16 * q
                or 16 * q + 2 <= m <= 21 * q
            ):
                drop(m)
            if 4 * q <= k <= 5 * q and (
                L <= m <= 11 * q + delta
                or 4 * q + L <= m <= 16 * q
                or 8 * q + L + 2 * (k == 4 * q) <= m <= 25 * q - k
            ):
                drop(m)
            if six and 4 * q <= k <= 6 * q and L <= m <= 13 * q + delta:
                drop(m)
            if 8 * q + L <= m <= 11 * q + 1:
                drop(m)
            if six and 5 * q + L <= m <= 7 * q + eta:
                drop(m)
        more(q, k, drop)
    for q, z, *tail in patterns:
        if z != k:
            continue
        r = tail[5]
        for d, weights in ((2, [1, 2, 3]), (3, [0, 1, 2, 3, 4]), (4, [0, 2, 3, 4, 5])):
            if any(2 * a.bit_count() + delta > d * q for a in tail[:4]):
                continue
            # Explicit sums avoid use of the closed formulas in the generator.
            sums = {0}
            for _ in range(q - r):
                sums = {s + w for s in sums for w in weights}
            for y in sums:
                if d * r + y >= 2 * r + delta or r == y == 0:
                    drop(4 * d * q + d * r + y)
    return remainder


def verify(patterns, direct):
    maskcheck(patterns)
    needed = set()
    trials, total = 0, 0
    for k in range(1, 155):
        for d in (0, 1):
            needed.update((m, k, d) for m in uncovered(k, d, patterns))
            trials += 1
            total += 6 * k + 62 - (2 * k + d) + 1
    cases = set(direct)
    require(
        cases == needed, f"missing {sorted(needed-cases)[:6]}, extra {sorted(cases-needed)[:6]}"
    )
    require(len(direct) == len(needed) == 563, "incorrect or duplicate direct entries")
    require((trials, total) == (308, 114730), "region cardinality")
    print(
        f"PASS  intervals={trials}  pairs_of_orders={total}  via_rules={total-len(needed)}  direct={len(needed)}  uncovered=0"
    )


def index(file, columns):
    with open(ROOT / "indices" / file, encoding="ascii", newline="") as f:
        return [tuple(int(r[c]) for c in columns.split()) for r in DictReader(f)]


if __name__ == "__main__":
    verify(
        index("masks.csv", "q k mask1 mask2 mask3 mask4 mask5 a5 n2"),
        index("direct.csv", "m k delta"),
    )
