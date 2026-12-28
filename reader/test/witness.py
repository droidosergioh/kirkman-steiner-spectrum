#!/usr/bin/env python3
"""Regenerate a separate set of schedule fingerprints using only the Python constructor.

All direct certificates, the first case of every selected rule, the two ends of
the two largest marked orders, and one midpoint per finite window are included.
"""

import csv
import hashlib
from pathlib import Path
import struct
import sys
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from plan import need, cases, read_rules


def sample_keys(rules):
    seen = set()
    for _, k, d, u, a, b in cases():
        for m in range(a, b + 1):
            v = 6 * m + 3
            rule = rules[v, u]
            tag = rule.split(" ")[0]
            key = tag not in seen
            mid = m == (a + b + 1) // 2
            edge = k == 154 and m in (a, b)
            seen.add(tag)
            if tag == "direct" or key or mid or edge:
                yield v, u, rule
    need(len(seen) == 18, "missing rule")


def compute(build, v, u, rule):
    trace = []
    blocks = build(v, u, trace=trace)
    need(rule == " ".join(map(str, trace[0][2:])), f"rule mismatch at {(v,u)}")
    h = hashlib.sha256()
    row = struct.Struct(f"<{v}H")
    for partition in blocks:
        h.update(row.pack(*(x for b in partition for x in b)))
    return h.hexdigest(), len(trace)


def main():
    if len(sys.argv) != 3:
        sys.exit(
            "Run python3 -IB test/witness.py /path/to/Steiner-spectrum samples.csv"
        )
    root = Path(sys.argv[1]).resolve()
    sys.path.insert(0, str(root / "code"))
    from build import build

    rules = read_rules()
    todo = list(sample_keys(rules))
    np = sum(v * (v - 1) // 2 for v, u, _ in todo)
    print("Orders", len(todo), "pairs", np, flush=True)
    total = 0
    start = time.monotonic()
    with Path(sys.argv[2]).open("x", encoding="ascii", newline="") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["v", "u", "rule", "subproblems", "sha256"])
        for i, (v, u, rule) in enumerate(todo, 1):
            digest, n = compute(build, v, u, rule)
            out.writerow([v, u, rule, n, digest])
            total += v * (v - 1) // 2
            if i % 50 == 0 or i > len(todo) - 10:
                f.flush()
                print(i, v, u, total, round(time.monotonic() - start), flush=True)
    need(np == total, "unexpected total")
    print("PASS Python sample", len(todo), "schedules", np, "pairs")


if __name__ == "__main__":
    main()
