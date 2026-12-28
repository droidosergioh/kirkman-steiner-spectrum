#!/usr/bin/env python3
"""The induction on the number of cells, independent of the four large cyclic starters.

Run python3 recursive.py 501 for a specific order v = 6n+3, with n odd >= 5.
No arguments means verify every small ingredient and all six exceptional cases.
"""

from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import argparse
import csv
import sys

from check import (
    EXCEPTIONS,
    Invalid,
    complete,
    cyclic,
    four,
    need,
    output_file,
    table,
    test_schedule,
)

# Additional one-step choices with k=4q+r+s, inherited from the earlier maximal-case study.
SHORT = {
    83: (9, 5, 0),
    87: (9, 7, 0),
    107: (11, 9, 0),
    111: (11, 11, 0),
    139: (13, 13, 4),
    179: (19, 13, 0),
}


def five_small():
    base = table("frames/small5.txt", [4] * 24)
    need([r for r, *_ in base] == [i // 8 for i in range(24)], "bad seed class")
    need(all(0 <= x < 30 for _, *t in base for x in t), "bad seed label")
    return [
        [tuple((x + 6 * a) % 30 for x in row) for b, *row in base if r == b]
        for a in range(5)
        for r in range(3)
    ]


def six():
    base = table("frames/six6-oc.txt", [4] * 48)
    need([r for r, *_ in base] == [0] * 4 + [1] * 4 + [2] * 20 + [3] * 20, "bad seed order")
    need(all(0 <= x < 72 for _, *t in base for x in t), "bad six-group label")

    def move(x, a, j):
        b, y = divmod(x, 12)
        return 12 * (5 if b == 5 else (b + a) % 5) + 3 * (y // 3) + (x + j) % 3

    return [
        [
            tuple(move(x, a, j) for x in row)
            for b, *row in base
            if b == (r if hole == 5 else r + 2)
            for a in (range(5) if hole == 5 else [hole])
        ]
        for hole in range(6)
        for r in range(2)
        for j in range(3)
    ]


def parameters(k):
    """Write k=4q+r+s. The two truncated group sizes are zero or at least two."""
    need(k >= 22, "k too small")
    if k <= 66:
        q = next(q for q in (5, 7, 9, 11) if 4 * q + 2 <= k <= 6 * q)
    else:
        bound = (k - 2) // 4
        q = next(q for q in range(bound, bound - 4, -1) if q % 6 in (1, 5))
    d = k - 4 * q
    if d <= q:
        r, s = d, 0
    elif d == q + 1:
        r, s = q - 1, 2
    else:
        r, s = q, d - q
    need(q >= 5 and (q == 9 or q % 6 in (1, 5)), "invalid transversal order")
    need(4 * q + r + s == k and 2 <= r <= q and (s == 0 or 2 <= s <= q), "split")
    return q, r, s


def td(q, r, s):
    """Rows are x,y,x+y,x+2y,x+3y,x+4y over the indicated ring.
    At q=9 the slopes are 1,2,w,1+w, with w^2=-1 over the field of order 3.
    """

    def coords(x, y):
        if q != 9:
            return [x, y] + [(x + i * y) % q for i in range(1, 5)]
        u, v, w, z = x % 3, x // 3, y % 3, y // 3
        return [x, y] + [
            (u + a * w - b * z) % 3 + 3 * ((v + a * z + b * w) % 3)
            for a, b in ((1, 0), (2, 0), (0, 1), (1, 1))
        ]

    buckets = [list(range(i * q, i * q + q)) for i in range(4)]
    buckets += [list(range(4 * q, 4 * q + r)), list(range(4 * q + r, 4 * q + r + s))]
    expected = {(x, y) for a, b in combinations(buckets, 2) for x in a for y in b}
    blocks = []
    for x, y in product(range(q), repeat=2):
        row = tuple(v[z] for v, z in zip(buckets, coords(x, y)) if z < len(v))
        for pair in combinations(row, 2):
            need(pair in expected, "invalid or repeated transversal pair")
            expected.remove(pair)
        blocks.append(row)
    need(not expected, "missing transversal pair")
    return buckets, blocks


@lru_cache(maxsize=None)
def ingredient(m):
    funcs = {4: four, 5: lambda: cyclic(6, 5), 6: six}
    result = funcs[m]()
    test_schedule(result, 6, m)
    return result


@lru_cache(maxsize=None)
def build(n, short=False, g=3):
    """Split each twelve-point bundle into 6/g groups with g marked points."""
    need(g in (1, 3) and (not short or g == 3), "unavailable frame parameters")
    h = 6 // g
    need(n % h == 1 and n >= (5 if g == 3 else 1), "inadmissible frame size")
    k = (n - 1) // h
    if n == 1:
        out = [[]]
    elif k <= 21:
        out = five_small() if n == 5 else cyclic(g, n)
    else:
        if short:
            need(n in SHORT, "no tabulated construction for this order")
        args = SHORT[n] if short else parameters(k)
        groups, rows = td(*args)
        need(h * sum(map(len, groups)) + 1 == n, "incorrect master size")
        out = [[] for _ in range(g * n)]
        for row in rows:

            def embed(x):
                i, u = divmod(x, 12)
                b, j = divmod(u, 6)
                return 2 * g * (h * row[i] + j // g) + g * b + j % g

            for c, blocks in enumerate(ingredient(len(row))):
                target = 6 * row[c // 6] + c % 6
                out[target].extend(tuple(embed(x) for x in t) for t in blocks)
        for group in groups:
            if not group:
                continue
            labels = [h * x + i for x in group for i in range(h)] + [n - 1]
            for c, blocks in enumerate(build(len(labels), g=g)):
                target = g * labels[c // g] + c % g
                out[target].extend(
                    tuple(2 * g * labels[x // (2 * g)] + x % (2 * g) for x in t) for t in blocks
                )
    test_schedule(out, g, n)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("v", type=int, nargs="*")
    parser.add_argument("--export", type=Path)
    parser.add_argument("--short", action="store_true", help="use the parameters in Table 1")
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    stats = []
    if not args.v and not args.short:
        for i in (4, 5, 6):
            stats.append(test_schedule(ingredient(i), 6, i))
        for n in range(5, 44, 2):
            stats.append(test_schedule(build(n), 3, n))
    for v in args.v or [6 * n + 3 for n in EXCEPTIONS]:
        need(v >= 33 and v % 12 == 9, "need v >= 33 congruent to 9 modulo 12")
        n = (v - 3) // 6
        need(not args.short or n in SHORT, "need a Table 1 order")
        frame = build(n, args.short)
        kts = complete(frame, n)
        stats.append(test_schedule(kts, 3, n, kts=True))
        if args.export:
            label = "table1" if args.short else "recursive"
            output_file(args.export / f"{label}_{v}.csv", kts)
    w = csv.DictWriter(sys.stdout, fieldnames=stats[0], lineterminator="\n")
    w.writeheader()
    w.writerows(stats)


if __name__ == "__main__":
    try:
        main()
    except (Invalid, OSError, ValueError) as err:
        sys.exit(f"FAIL {err}")
