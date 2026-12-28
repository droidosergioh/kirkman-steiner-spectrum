#!/usr/bin/env python3
"""Build a maximum proper Steiner subsystem for any admissible KTS order v >= 9.

Example: python3 maximum.py 9 15 21 27 33 267 501 --export examples
The labels 0,...,u-1 form the subsystem. The regular checks use O(v^2) space.
"""

import argparse
import csv
from pathlib import Path
import sys

from check import complete, need, output_file
from fano import check_kts, order21
from recursive import build


def maximum(v):
    """Return the largest order and a schedule, using zero-based point labels."""
    need(v >= 9 and v % 6 == 3, "v must be at least 9 and congruent to 3 modulo 6")
    if v == 21:
        return 9, order21()
    if v % 12 == 3:
        n = (v - 1) // 2

        def point(x):
            return n * (x % 2) + x // 2

        return n, [
            [tuple(map(point, t)) for t in row] + [(i, n + i, 2 * n)]
            for i, row in enumerate(build(n, g=1))
        ]
    n = (v - 3) // 6
    frame = [[], [], []] if n == 1 else build(n)
    rounds = complete(frame, n)

    def point(x):
        if x >= 6 * n:
            return x
        group, label = divmod(x, 6)
        return (3 * n) * (label // 3) + 3 * group + label % 3

    return 3 * n, [[tuple(map(point, t)) for t in row] for row in rounds]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("v", type=int, nargs="*")
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    examples = sorted([9, 21, 33, 45, 129, 267, 363, 483, 819, 921] + list(range(15, 256, 12)))
    writer = None
    for v in args.v or examples:
        u, schedule = maximum(v)
        best = max(j for j in range(3, (v - 1) // 2 + 1) if j % 6 in (1, 3))
        need(u == best, "order does not attain the maximal admissible bound")
        row = check_kts(v, u, schedule)
        if writer is None:
            writer = csv.DictWriter(sys.stdout, fieldnames=row, lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)
        if args.export:
            output_file(args.export / f"maximum_{v}.csv", schedule)
        build.cache_clear()


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as exc:
        sys.exit(f"FAIL {exc}")
