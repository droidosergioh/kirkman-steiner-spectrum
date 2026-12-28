#!/usr/bin/env python3
"""Check typeset numerical data against incidence definitions and the finite reduction.

Uses Python 3.10+ and Poppler's pdftotext -layout on the distributed PDF.
Pass a different path to audit a new PDF. The separate reduction.py performs a
second finite reduction without importing the interval generator.
"""

import argparse
import csv
import json
import re
import subprocess
from itertools import combinations, product
from pathlib import Path
from collections import Counter
from math import gcd
from reduction import verify, require, index, CORES

ROOT = Path(__file__).resolve().parents[1]


def plain(s):
    return "".join(s.split())


def certificate(text):
    """Expand wrapped lines of class-labelled, six-digit triple representatives."""
    out = {}
    for line in text.splitlines():
        if not re.fullmatch(r"\s*(?:\d{1,2})?(?:\s+\d{6}){5,6}\s*", line):
            continue
        row = line.split()
        if len(row[0]) < 6:
            c = int(row.pop(0))
            require(c not in out, "repeated seed index")
            out[c] = []
        for num in row:
            out[c].append(tuple(int(num[k : k + 2]) for k in (0, 2, 4)))
    return out


def check_incidence(classes, v, marked, hole):
    allowed = set()
    for x, y in combinations(range(v), 2):
        if not hole or x // 12 != y // 12:
            allowed.add((x, y))
    count = 0
    for a, C in enumerate(classes):
        points = set(range(v))
        if hole:
            h = a // 6
            points -= set(range(12 * h, 12 * (h + 1)))
        for T in C:
            require(sum(x in marked for x in T) != 2, "two marked points")
            for x in T:
                points.remove(x)
            for pair in combinations(sorted(T), 2):
                allowed.remove(pair)
            count += 3
        require(not points, "incomplete class")
    require(not allowed, "uncovered pair")
    return count


def seed4(text, panels):
    data = certificate(text)
    require(
        set(data) == set(range(4)) and all(len(r) == 12 for r in data.values()),
        "4-group representatives",
    )

    def image(p, i, j):
        b, t = divmod(p, 12)
        c, z = divmod(t, 3)
        if b == 3:
            z += (0, 1, 2, 1)[c] * i
        else:
            b = (b + i) % 3
        return 12 * b + 3 * c + (z + j) % 3

    F = []
    for h in range(4):
        for r in ((0, 1) if h == 3 else (2, 3)):
            for j in range(3):
                F.append([[image(x, h % 3, j) for x in t] for t in data[r]])
    require(F == panels["u2n4"][-1], "seed differs from certificate")
    n = check_incidence(F, 48, {x for x in range(48) if x % 12 < 6}, True)
    require(n == 864, "frame size")
    print(f"PASS  four-group frame from supplementary file  classes={len(F)}  pairs={n}")


def splits(text):
    rows = {}
    for line in text.splitlines():
        m = re.fullmatch(r"\s*(2n\s*\+\s*1|n|q|r|s)((?:\s+\d+){6})\s*", line)
        if m:
            label = plain(m[1])
            require(label not in rows, "duplicate split row")
            rows[label] = tuple(map(int, m[2].split()))
    require(sorted(rows) == ["2n+1", "n", "q", "r", "s"], "split rows")
    require(rows["2n+1"] == (83, 87, 107, 111, 139, 179), "split group counts")
    for groups, n, q, r, s in zip(*(rows[k] for k in ("2n+1", "n", "q", "r", "s"))):
        require(groups == 2 * n + 1 and n == 4 * q + r + s, "split sum")
        require(q >= 5 and (gcd(q, 6) == 1 or q == 9), "TD(6,q)")
        require(2 <= r <= q and (s == 0 or 2 <= s <= q), "split truncation")
        require(all(5 <= 2 * w + 1 <= 35 for w in (q, r, s) if w), "small fill")
    print("PASS  six printed splits for g=3")


def seed27(text):
    data = certificate(text)
    require(
        set(data) == {0, 1, 4, 7, 10} and sum(map(len, data.values())) == 28,
        "order-27 representatives",
    )
    Q = [[] for _ in range(13)]
    for c, T in data.items():
        for triple in T:
            orbit = set()
            for e, h in product((-1, 1), range(3)):

                def move(x):
                    if x == 0:
                        return 0
                    b, z = divmod(x - 1, 3)
                    return 1 + 3 * b + (e * z + h) % 3

                def point(x):
                    if x < 7:
                        return move(x)
                    if x < 9:
                        return x if e > 0 else 15 - x
                    b, z = divmod(x - 9, 3)
                    if e == -1:
                        b ^= 1
                    return 9 + 3 * b + (e * z + h) % 3

                orbit.add((move(c), tuple(sorted(map(point, triple)))))
            for a, U in orbit:
                Q[a].append(U)
    n = check_incidence(Q, 27, set(range(7)), False)
    require(n == 351, "Fano schedule size")
    print(f"PASS  order 27 with seven marks from PDF  classes={len(Q)}  pairs={n}")


PANELROWS = """Abd d=1,2 and b=4,5,6 6
Abd d=3,4,5 and b=4,5 6
A32 B2 Bi i=1,2,3 3
A33 B3 Bi i=0,1,2,3,4 5
A34 B4 Bi i=0,2,3,4,5 5
A4d Bi d=2,i=1,2,3 or d=3,i=1,2,3,4 7
A4d Bi d=4,i=2,3,4,5 or d=5,i=4,5 6
A4d Ai (d,i)=(2,3),(3,2),(3,4),(4,2),(4,3) 5
A42 B2 Bi i=1,2,3 3
A52 Bi i=1,2,3 3
A52 A3 1
A43 B3 B2,A53 B2 2
B15 B2 1
Total 53"""

REGULAR = """T2 5 3q≤k≤4q 9q+δ 11q+δ
T3 5 3q≤k≤4q 12q 16q
T4 5 3q≤k≤4q 16q+2 21q
D2 5 4q≤k≤5q L 11q+δ
D3 5 4q≤k≤5q 4q+L 16q
D4 5 4q≤k≤5q 8q+L+2[k=4q] 25q−k
S 6 4q≤k≤6q L 13q+δ
H 5 k≥1 8q+L 11q+1
E 6 k≥1 5q+L 7q+η(q)"""


def check_panels(text, panels):
    require(plain(PANELROWS) in plain(text), "printed Table 1")
    expected = []

    def add(d, b, white=(), extra=()):
        expected.append(
            tuple(sorted([(d, 6)] * b + [(i, 0) for i in white if i] + [(i, 6) for i in extra]))
        )

    for d in range(1, 6):
        for b in range(4, 7 if d <= 2 else 6):
            add(d, b)
    for d, I in ((2, [1, 2, 3]), (3, [0, 1, 2, 3, 4]), (4, [0, 2, 3, 4, 5])):
        for i in I:
            add(d, 3, [d, i])
    for d, a, b in ((2, 1, 3), (3, 1, 4), (4, 2, 5), (5, 4, 5)):
        for i in range(a, b + 1):
            add(d, 4, [i])
    for d, i in ((2, 3), (3, 2), (3, 4), (4, 2), (4, 3)):
        add(d, 4, extra=[i])
    for i in [1, 2, 3]:
        add(2, 4, [2, i])
        add(2, 5, [i])
    add(2, 5, extra=[3])
    add(3, 4, [3, 2])
    add(3, 5, [2])
    add(0, 0, [1] * 5 + [2])
    actual = []
    cores = set()
    for label, (W, A, P) in panels.items():
        if label.startswith("core"):
            q = int(label[4:])
            require(W == [2] * q and A == [6] * q, "uniform core")
            cores.add(q)
        else:
            actual.append(tuple(sorted((w, a) for w, a in zip(W, A) if w)))
    require(
        cores == CORES and len(actual) == 53 and Counter(expected) == Counter(actual),
        "row shapes",
    )
    print(f"PASS  Table 1  frames={len(actual)}  separate uniform cores={len(cores)}")


def printed_data(maskpage, directpage):
    masks = []
    for line in maskpage.splitlines():
        if re.fullmatch(r"\s*\d+(?:\s+\d+){7}\s*", line):
            masks.append((*map(int, line.split()), 0))
    require(
        sorted(masks) == sorted(index("masks.csv", "q k mask1 mask2 mask3 mask4 mask5 a5 n2")),
        "Table 3 and the zero two-mark count",
    )
    direct = []
    count = 0
    for line in directpage.splitlines():
        if not re.fullmatch(r"\s*\d{1,2}\s+[\d–—, ]+", line):
            continue
        row = re.split(r"\s{2,}", line.strip())
        require(len(row) == 3, "Table 4 spacing")
        count += 1
        for d, t in enumerate(row[1:]):
            if t == "—":
                continue
            for z in t.split(", "):
                ends = list(map(int, z.split("–")))
                require(1 <= len(ends) <= 2 and ends[0] <= ends[-1], "Table 4 range")
                direct.extend((m, int(row[0]), d) for m in range(ends[0], ends[-1] + 1))
    require(count == 16 and sorted(direct) == sorted(index("direct.csv", "m k delta")), "Table 4")
    print(
        f"PASS  Table 3  rows={len(masks)}  Table 4  rows={count}  direct systems={len(direct)}"
    )
    verify(masks, direct)


def records(file):
    with open(ROOT / "indices" / file, encoding="ascii", newline="") as f:
        return list(csv.DictReader(f))


def counts(text, last):
    D = records("direct.csv")
    P = records("pieces.csv")
    B = records("bases.csv")
    tests = [
        ("Direct systems", D),
        ("Local frames and uniform cores", [r for r in P if r["kind"] == "frame"]),
        ("Partial fillings", [r for r in P if r["kind"] == "hole"]),
        ("Small uniform frames", [r for r in B if r["design"] == "uniform"]),
        ("Small full systems", [r for r in B if r["design"] != "uniform"]),
        ("Total", D + P + B),
    ]
    for name, rows in tests:
        T = sum(int(x["triples"]) for x in rows)
        N = sum(int(x["pairs"]) for x in rows)
        z = [plain(l) for l in text.splitlines() if l.strip().startswith(name)]
        require(
            z == [plain(name) + str(len(rows)) + str(T) + str(N)] and 3 * T == N,
            "Table 5 " + name,
        )
    print(f"PASS  Table 5  lists={len(rows)}  triples={T}  pairs={N}")
    out = []
    for v, u in ((27, 7), (33, 7), (39, 7), (501, 249), (645, 321), (1077, 537)):
        out.append(
            "".join(
                map(str, (v, u, v // 2, v * (v - 1) // 6, v * (v - 1) // 2, u * (u - 1) // 2))
            )
        )
    lines = [plain(l) for l in last.splitlines() if re.fullmatch(r"\s*\d+(?:\s+\d+){5,}\s*", l)]
    require(out == lines, "Table 6")
    print("PASS  Table 6  examples=6")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", nargs="?", type=Path, default=ROOT / "paper" / "main.pdf")
    args = parser.parse_args()
    pages = (
        subprocess.check_output(["pdftotext", "-enc", "UTF-8", "-layout", str(args.pdf), "-"])
        .decode("utf-8")
        .split("\f")
    )
    if not pages[-1].strip():
        pages.pop()

    def section(needle):
        p = [s for s in pages if needle in s]
        require(len(p) == 1, "missing or duplicate section " + needle)
        return p[0]

    print(f"pdftotext -layout  pages={len(pages)}")
    panels = json.loads((ROOT / "data" / "panels.json").read_text())
    seed4((ROOT / "paper" / "frame4.txt").read_text(encoding="ascii"), panels)
    splits(section("Six splits."))
    seed27(section("A seven-point subsystem at order 27"))
    check_panels(section("Table 1. Local frames."), panels)
    require(plain(REGULAR) in plain(section("Table 2. Intervals used")), "Table 2")
    print("PASS  Table 2  interval rules=9")
    printed_data(section("Table 3. The 21 marking"), section("Table 4. Direct inputs."))
    counts(section("Table 5. Incidence checks"), section("Table 6. Three small Fano"))
    section("python3 code/build.py 681 93 --trace --export example.csv")
    print("PASS  printed command")


if __name__ == "__main__":
    main()
