#!/usr/bin/env python3
"""Check all orders and formula counts in the per-window output or merged ledger.

Rebuilding and checking each schedule requires test/full.js. This script validates
the resulting records, their agreement with the paper's tables, and overlap with
previous independent hashes. It does not reconstruct the triples.
"""

import argparse
from collections import Counter
import csv
from contextlib import ExitStack
from hashlib import sha256
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
from plan import cases, need, read_rules, summary_line
from witness import sample_keys

HEADER = "v,u,rule,rounds,triples,pairs,inner_pairs,subproblems,sha256".split(",")
SIZES = HEADER[3:8]
COUNT = HEADER[3:7]


def digest(file):
    return sha256(file.read_bytes()).hexdigest()


def read_records(stream, name):
    r = csv.DictReader(stream)
    need(r.fieldnames == HEADER, f"bad header in {name}")
    return r


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--dir", type=Path, help="directory written by full.js")
    source.add_argument(
        "--ledger",
        type=Path,
        default=ROOT / "results" / "orders.csv",
        help="one combined CSV in increasing (u,v) order",
    )
    parser.add_argument(
        "--merge", type=Path, help="write a new combined CSV from --dir"
    )
    parser.add_argument(
        "--progress",
        action="store_true",
        help="check completed windows only. Requires --dir, prohibits --merge.",
    )
    args = parser.parse_args()
    need(
        not args.progress or args.dir and not args.merge, "--progress needs only --dir"
    )
    need(not args.merge or args.dir, "--merge requires --dir")
    with (HERE / "expected.csv").open() as f:
        samples = {(int(r["v"]), int(r["u"])): r["sha256"] for r in csv.DictReader(f)}
    need(len(samples) == 993, "sample coverage")
    rules = read_rules()
    extra = {}
    witness = HERE / "witness.csv"
    if witness.exists():
        with witness.open(encoding="ascii") as f:
            for r in csv.DictReader(f):
                key = int(r["v"]), int(r["u"])
                need(key not in extra, "duplicate Python sample")
                extra[key] = (r["sha256"], int(r["subproblems"]), r["rule"])
    if not args.progress:
        need(
            len(extra) == 891
            and {(v, u, rule) for (v, u), (_, _, rule) in extra.items()}
            == set(sample_keys(rules)),
            "incomplete Python sample",
        )
        need(sum(v * (v - 1) // 2 for v, u in extra) == 874724556, "sample pair count")
    with (HERE / "windows.csv").open() as f:
        windows = list(csv.DictReader(f))
    need(len(windows) == 308, "window count")
    hits = done = 0
    extra_hits = common = 0
    totals, tagcount, calls = Counter(), Counter(), Counter()
    seen = set()
    with ExitStack() as stack:
        if args.dir:
            expected = " ".join(
                digest(ROOT / q) for q in ("tool/engine.js", "bank.json")
            )
            need(
                (args.dir / "inputs.sha256").read_text(encoding="ascii").strip()
                == expected,
                "engine or data changed",
            )
            actual = {f.name for f in args.dir.glob("*.csv")}
            need(actual <= {f"{i:03d}.csv" for i in range(308)}, "unexpected CSV file")
        else:
            stream = stack.enter_context(args.ledger.open(encoding="ascii", newline=""))
            orders = read_records(stream, args.ledger)
        if args.merge:
            sink = stack.enter_context(
                args.merge.open("x", encoding="ascii", newline="")
            )
            writer = csv.DictWriter(sink, HEADER, lineterminator="\n")
            writer.writeheader()
        for i, k, d, u, a, b in cases():
            meta = windows[i]
            key = tuple(
                int(meta[s])
                for s in ("id", "k", "delta", "u", "min_v", "max_v", "systems")
            )
            need(
                key == (i, k, d, u, 6 * a + 3, 6 * b + 3, b - a + 1),
                "bad window summary",
            )
            if args.dir:
                file = args.dir / f"{i:03d}.csv"
                if args.progress and not file.exists():
                    continue
                with file.open(encoding="ascii", newline="") as f:
                    rows = list(read_records(f, file))
                need(len(rows) == b - a + 1, f"bad window size {i}")
                rows.reverse()
                window = iter(rows)
            else:
                window = orders
            h = sha256()
            tab = Counter()
            ns = []
            for m in range(a, b + 1):
                v = 6 * m + 3
                r = next(window, None)
                need(
                    r and None not in r and None not in r.values(),
                    f"missing record at {v},{u}",
                )
                need((r["v"], r["u"]) == (str(v), str(u)), f"wrong record at {v},{u}")
                want = (
                    (v - 1) // 2,
                    v * (v - 1) // 6,
                    v * (v - 1) // 2,
                    u * (u - 1) // 2,
                )
                need(tuple(int(r[x]) for x in COUNT) == want, f"bad counts at {v},{u}")
                tag = r["rule"]
                need(tag == rules[v, u], f"bad rule at {v},{u}")
                tagcount[tag.split()[0]] += 1
                n = int(r["subproblems"])
                need(n >= 1, f"bad call count at {v},{u}")
                h.update(summary_line(v, u, tag, n))
                calls[n] += 1
                ns.append(n)
                val = r["sha256"]
                need(
                    re.fullmatch("[a-f0-9]{64}", val) and val not in seen,
                    f"bad or duplicate digest at {v},{u}",
                )
                seen.add(val)
                if (v, u) in samples:
                    need(
                        samples[v, u] == val,
                        f"Python and JS schedules differ at {v},{u}",
                    )
                    hits += 1
                if (v, u) in extra:
                    need(
                        (val, n, tag) == extra[v, u],
                        f"Python sample mismatch for {v},{u}",
                    )
                    extra_hits += 1
                    common += int((v, u) in samples)
                tab.update({x: int(r[x]) for x in SIZES})
                if args.merge:
                    writer.writerow(r)
            need(
                h.hexdigest() == meta["trace_sha256"],
                f"call graph mismatch in window {i}",
            )
            need(
                all(tab[x] == int(meta[x]) for x in SIZES)
                and min(ns) == int(meta["min_calls"])
                and max(ns) == int(meta["max_calls"]),
                f"window mismatch at {i}",
            )
            totals.update(tab)
            done += 1
        if not args.dir:
            need(next(orders, None) is None, "trailing records")
    if not args.progress:
        need(
            done == 308 and len(seen) == 114730 and totals["pairs"] == 466369134000,
            "the complete table is required",
        )
        need(hits == len(set(rules) & set(samples)), "coverage of reference examples")
        need(tagcount["direct"] == 563, "direct tables")
        need(extra_hits == len(extra), "extra sample coverage")
    print(
        ("PROGRESS ONLY" if args.progress else "PASS full ledger"),
        done,
        "windows and",
        len(seen),
        "schedules",
    )
    for s in SIZES:
        print(s, totals[s])
    print("Python matches in this region from expected.csv", hits)
    print("Python matches from witness.csv", extra_hits)
    print("Distinct Python matches in the finite region", hits + extra_hits - common)
    print("Rules", dict(sorted(tagcount.items())))
    print("Frequencies of numbers of distinct subproblems", dict(sorted(calls.items())))
    if args.merge or not args.dir:
        print("Ledger SHA-256", digest(args.merge or args.ledger))


if __name__ == "__main__":
    main()
