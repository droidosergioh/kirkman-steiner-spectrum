#!/usr/bin/env python3
"""Check the small uniform frames, KTS(21) and small Fano fillings."""

import argparse
import csv
import io
import subprocess
import sys
from incidence import check, CrossCheck
from build import recursive, maximum, fano
from ingredients import root


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--python-only", action="store_true")
    parser.add_argument("--write-index", action="store_true")
    args = parser.parse_args()
    buf = io.StringIO()
    out = csv.writer(buf, lineterminator="\n")
    out.writerow(
        ["design", "g", "n", "points", "marks", "classes", "triples", "pairs", "inner_pairs"]
    )
    with CrossCheck(not args.python_only) as v:
        for g in (1, 3):
            for k in range(1 if g == 1 else 2, 22):
                n = (6 // g) * k + 1
                W = [2 * g] * n
                A = [g] * n
                F = recursive.build(n, g=g)
                record = v.test("frame", f"f{g}_{n}", W, A, F)
                out.writerow(["uniform", g, n, sum(W), sum(A), *record])
        a, G = maximum.maximum(21)
        check(a == 9, "the 21-point base")
        record = v.test("base", "order21", [21], [a], G)
        out.writerow(["order21", "", "", 21, a, *record])
        for n in range(2, 22):
            points = 6 * n + 3
            H = fano.build(n)
            record = v.test("base", f"fano{n}", [points], [7], H)
            out.writerow(["Fano", "", "", points, 7, *record])
    path = root / "indices" / "bases.csv"
    data = buf.getvalue().encode("ascii")
    if args.write_index:
        path.write_bytes(data)
    check(path.read_bytes() == data, "base index mismatch")
    print("PASS  uniform and Fano bases")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(f"FAIL  {exc}")
