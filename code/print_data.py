#!/usr/bin/env python3
"""Regenerate the four numerical table bodies in the manuscript."""

from collections import defaultdict
from pathlib import Path
import csv
import sys

root = Path(__file__).resolve().parents[1]


def data(key):
    with open(root / "indices" / f"{key}.csv", newline="", encoding="ascii") as f:
        return list(csv.DictReader(f))


def compress(X):
    parts = []
    for x in sorted(X):
        if parts and parts[-1][1] == x - 1:
            parts[-1][1] = x
        else:
            parts.append([x, x])
    return ", ".join(f"{a}--{b}" if a != b else str(a) for a, b in parts) or "---"


def fmt(x):
    return f"{int(x):,}".replace(",", r"\,")


def row(A):
    return " & ".join(map(str, A)) + r"\\" + "\n"


def tables():
    mask = ""
    last = None
    for x in sorted(data("masks"), key=lambda p: (int(p["q"]), int(p["k"]), int(p["a5"]))):
        if last and last != x["q"]:
            mask += "\\addlinespace[2pt]\n"
        last = x["q"]
        mask += row(
            x[h] for h in ("q", "k", "mask1", "mask2", "mask3", "mask4", "mask5", "a5")
        )
    D = defaultdict(list)
    for x in data("direct"):
        D[int(x["k"]), x["delta"]].append(int(x["m"]))
    direct = "".join(
        row([k, compress(D[k, "0"]), compress(D[k, "1"])]) for k in sorted({k for k, d in D})
    )
    totals = ""
    allrows = []
    for name, p in [
        ("Direct systems", data("direct")),
        ("Local frames and uniform cores", [x for x in data("pieces") if x["kind"] == "frame"]),
        ("Partial fillings", [x for x in data("pieces") if x["kind"] == "hole"]),
        ("Small uniform frames", [x for x in data("bases") if x["design"] == "uniform"]),
        ("Small full systems", [x for x in data("bases") if x["design"] != "uniform"]),
        ("Total", allrows),
    ]:
        if p is allrows:
            totals += "\\midrule\n"
        else:
            allrows.extend(p)
        totals += row(
            [name, len(p), *(fmt(sum(int(i[h]) for i in p)) for h in ("triples", "pairs"))]
        )
    special = [(27, 7), (33, 7), (39, 7), (501, 249), (645, 321), (1077, 537)]
    specific = "".join(
        row(fmt(i[h]) for h in ("v", "u", "rounds", "triples", "pairs", "inner_pairs"))
        for i in data("samples")
        if (int(i["v"]), int(i["u"])) in special
    )
    return dict(direct=direct, masks=mask, totals=totals, specific=specific)


if __name__ == "__main__":
    for name, s in tables().items():
        p = root / "paper" / f"{name}.tex"
        if "--write" in sys.argv:
            p.write_text(s, encoding="ascii")
        if p.read_bytes() != s.encode("ascii"):
            sys.exit(f"FAIL  {p.name}")
        print(p.name, "PASS")
