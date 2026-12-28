#!/usr/bin/env python3
"""Regenerate the expected rule and subproblem counts from the paper's Python code.

No schedules are built here. The selected intervals are also checked separately.
Run with the path to the unpacked Steiner-spectrum folder, then an output CSV.
"""

import csv
from collections import Counter
import hashlib
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def need(ok, what):
    if not ok:
        raise ValueError(what)


def cases():
    for k in range(1, 155):
        for d in (0, 1):
            yield 2 * (k - 1) + d, k, d, 6 * k + 1 + 2 * d, 2 * k + d, 6 * k + 62


def read_rules():
    """Expand the selected subintervals, checking both endpoints."""
    mapping = {}
    with (HERE / "intervals.csv").open(encoding="ascii", newline="") as f:
        for r in csv.DictReader(f):
            k, d, u, a, b, x, y = [
                int(r[lab])
                for lab in ("k", "delta", "u", "first_m", "last_m", "lower", "upper")
            ]
            need(
                1 <= k <= 154 and d in (0, 1) and u == 6 * k + 1 + 2 * d,
                "invalid window",
            )
            need(
                x <= a <= b <= y and 2 * k + d <= a <= b <= 6 * k + 62,
                "invalid interval",
            )
            s = " ".join(
                filter(
                    None,
                    [
                        r[lab]
                        for lab in ("rule", "parameter1", "parameter2", "parameter3")
                    ],
                )
            )
            for m in range(a, b + 1):
                key = 6 * m + 3, u
                need(key not in mapping, f"overlap at {key}")
                mapping[key] = s
    need(len(mapping) == 114730, "missing interval")
    return mapping


def trace(m, k, d, choose, allocate):
    """Count distinct solve calls using the dependency graph of the construction."""
    seen = set()
    agenda = [(m, k)]
    main = None
    while agenda:
        w, a = agenda.pop()
        if (w, a) in seen:
            continue
        # (w,a,d)=(0,0,1) supplies one fully marked triple on a common
        # 3-set. It is an auxiliary filling, never a requested proper pair.
        need(
            (w >= 2 * a + d and a >= 0) or (w == a == 0 and d == 1),
            f"inadmissible subproblem {(w,a,d)} for {(m,k,d)}",
        )
        seen.add((w, a))
        rule = choose(w, a, d)
        if main is None:
            main = " ".join(map(str, rule))
        if rule[0] in ("tiny", "max", "fano", "direct"):
            continue
        if rule[0] == "trip":
            need(rule[1] < w, "no decrease for tripling")
            agenda.append((rule[1], a))
            continue
        spec = allocate(w, a, d, rule)
        for j, (n, p) in enumerate(zip(spec.W, spec.A)):
            if j == spec.last:
                n += (spec.c - 3) // 6
            elif not n or spec.c != 3:
                continue
            need(0 <= n < w, "invalid recursive size")
            agenda.append((n, p))
    return main, len(seen)


def summary_line(v, u, rule, n):
    return f"{v},{u},{rule},{n}\n".encode("ascii")


def main():
    if len(sys.argv) != 3:
        sys.exit(
            "Run python3 -IB test/plan.py /path/to/Steiner-spectrum new-summary.csv"
        )
    root = Path(sys.argv[1]).resolve()
    need(
        (root / "indices/intervals.csv").read_bytes()
        == (HERE / "intervals.csv").read_bytes(),
        "interval tables differ",
    )
    sys.path.insert(0, str(root / "code"))
    from scheme import choose, allocate

    index = read_rules()
    byrule = Counter()
    total = Counter()
    with Path(sys.argv[2]).open("w", encoding="ascii", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(
            [
                "id",
                "k",
                "delta",
                "u",
                "min_v",
                "max_v",
                "systems",
                "rounds",
                "triples",
                "pairs",
                "inner_pairs",
                "subproblems",
                "min_calls",
                "max_calls",
                "trace_sha256",
            ]
        )
        for i, k, d, u, a, b in cases():
            data = Counter()
            h = hashlib.sha256()
            calls = []
            for m in range(a, b + 1):
                v = 6 * m + 3
                tag, n = trace(m, k, d, choose, allocate)
                need(tag == index[v, u], f"wrong rule at {(v,u)}")
                calls.append(n)
                byrule[tag.split()[0]] += 1
                h.update(summary_line(v, u, tag, n))
                data.update(
                    {
                        "systems": 1,
                        "rounds": (v - 1) // 2,
                        "triples": v * (v - 1) // 6,
                        "pairs": v * (v - 1) // 2,
                        "inner_pairs": u * (u - 1) // 2,
                        "subproblems": n,
                    }
                )
            total.update(data)
            writer.writerow(
                [
                    i,
                    k,
                    d,
                    u,
                    6 * a + 3,
                    6 * b + 3,
                    *data.values(),
                    min(calls),
                    max(calls),
                    h.hexdigest(),
                ]
            )
            if i % 50 == 49:
                print(i + 1, total["systems"], flush=True)
    need(
        total["systems"] == 114730 and total["pairs"] == 466369134000,
        "unexpected region size",
    )
    print("PASS parameter verification")
    print("Totals", dict(total))
    print("Rules", dict(sorted(byrule.items())))


if __name__ == "__main__":
    main()
