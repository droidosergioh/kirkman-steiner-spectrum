#!/usr/bin/env python3
"""Exercise the schedule constructor separately from the Lean proof."""

import argparse
import csv
import io
import itertools
import subprocess
import sys
from build import build, recipe, pure9, core15, core9
from scheme import choose, allocate, split_nine
from ranges import root, proofs, CORE, BOUND
from arrays import grid
from incidence import check, inspect, CrossCheck
from collections import Counter


def cases():
    cases = {
        (3, 1),
        (9, 1),
        (9, 3),
        (15, 7),
        (27, 7),
        (33, 7),
        (39, 7),
        (51, 3),
        (501, 249),
        (645, 321),
        (1077, 537),
        (681, 141),
        (687, 141),
    }
    rules = set()
    for (k, d), terms in proofs().items():
        n = 2 * k + d
        for l, h, r in terms:
            label = r[0]
            key = (d, label, r[2] if label == "mark" else 0)
            if label == "six":
                q = r[1]
                key += (k > 5 * q, n > 11 * q + d)
            if label in ("four6", "tri6"):
                key += (r[-1],)
            if key not in rules:
                cases.add((6 * n + 3, 6 * k + 1 + 2 * d))
                rules.add(key)
            n = h + 1
    for m in (68, 73, 109, 113, 115, 117, 129, 130, 161, 210):
        cases.add((6 * m + 3, 13))
    return sorted(cases)


def symbolic():
    profiles = set()
    count = 0
    aliases = set()

    def one(m, k, d):
        r = choose(m, k, d)
        if r[0] in ("max", "direct", "trip", "fano", "tiny"):
            return
        s = allocate(m, k, d, r)
        if r[0] == "mark":
            z = (r, m)
            if z in aliases:
                return
            aliases.add(z)
            for row in grid(s.q):
                profiles.add(tuple(c[x] for c, x in zip(s.cols, row)))
        else:
            profiles.update(itertools.product(*(set(c) for c in s.cols)))

    for (k, d), terms in proofs().items():
        for m in range(2 * k + d, 6 * k + 63):
            one(m, k, d)
            count += 1
    print(f"Checked all {count} finite allocation choices", flush=True)
    for k in range(1, BOUND + 200):
        for d in (0, 1):
            values = {6 * k + 63, 6 * k + 64, 7 * k + 65, 14 * k + 11}
            if k >= BOUND:
                q = k // 4
                values.update([2 * k + d, 13 * q + d, 16 * q, 4 * k + 66, 4 * k + 67, 6 * k + 62])
            for m in values:
                one(m, k, d)
    for p in sorted(profiles):
        recipe(p)
    for n in range(23, 125001):
        split_nine(n)
    print(f"Found a row for each of {len(profiles)} different requests", flush=True)


def samples(extended, cpp):
    L = set(cases())
    if extended:
        L.update(
            (v, u) for v in range(3, 256, 6) for u in range(1, (v + 1) // 2, 2) if u % 6 in (1, 3)
        )
        L.update((6 * m + 3, 931) for m in (310, 500, 629, 687, 992, 993))
    log = Counter()
    idx = []
    with CrossCheck(cpp) as C:
        for i, (v, u) in enumerate(sorted(L)):
            if i % 50 == 0 or v > 1700:
                print(f"({i+1}/{len(L)})  v={v} u={u}", flush=True)
            tags = []
            P = build(v, u, trace=tags)
            log[tags[0][2]] += 1
            r = C.test("built", f"v{v}u{u}", [v], [u], P)
            idx.append([v, u, *r, " ".join(str(x) for x in tags[0][2:]), len(tags)])
            del P
    print(" ".join(f"{k}={log[k]}" for k in sorted(log)))
    return idx


def extra():
    tests = 0
    for q in CORE:
        for t in (1, 3):
            inspect("hole", "core15", [36 * q, 15], [6 * q, t], core15(q, t))
            tests += 1
    for s in range(3, 75):
        inspect("hole", "pure9", [6 * s, 9], [0, 0], pure9(s, {}))
        tests += 1
    for q in (2, 3, 7, 9, 10, 14, 30, 51):
        inspect("hole", "core9", [12 * q, 9], [6 * q, 3], core9(q))
        tests += 1
    print(f"Checked {tests} recursively built fillings", flush=True)
    invalid = [(9, 0), (3, 3), (7, 3), (21, 13), (27, 15), (33, 11), (51, 5), (21, 21), (0, 1)]
    for v, u in invalid:
        try:
            build(v, u)
        except ValueError:
            pass
        else:
            raise ValueError(f"accepted {(v,u)}")
    print(f"Rejected {len(invalid)} inadmissible inputs", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--extended", action="store_true", help="include all v up to 255 and six large orders"
    )
    parser.add_argument("--python-only", action="store_true")
    parser.add_argument("--write-index", action="store_true")
    args = parser.parse_args()
    symbolic()
    extra()
    records = samples(args.extended, not args.python_only)
    name = "extended.csv" if args.extended else "samples.csv"
    path = root / "indices" / name
    buf = io.StringIO()
    w = csv.writer(buf, lineterminator="\n")
    w.writerow(["v", "u", "rounds", "triples", "pairs", "inner_pairs", "rule", "subproblems"])
    w.writerows(records)
    data = buf.getvalue().encode("ascii")
    if args.write_index:
        path.write_bytes(data)
    check(path.read_bytes() == data, "sample index mismatch")
    print("PASS  recursive constructions")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(f"FAIL  {exc}")
