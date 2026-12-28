#!/usr/bin/env python3
"""Kirkman systems containing a Fano plane. All arithmetic is exact.

Run python3 fano.py 27 33 39 to check the three small open cases. No
arguments checks the full finite basis and a sample of the induction.
"""

from functools import lru_cache
from itertools import product, combinations
from pathlib import Path
import argparse
import csv
import sys
import check
import recursive

from check import DATA, Invalid, need, table


def read(v, u=7):
    file = f"fano/ks{v}.txt" if u == 7 else "order21.txt"
    r = (v - 1) // 2
    data = table(file, [4] * (v * r // 3))
    need(all(0 <= c < r and 0 <= x < v for c, *row in data for x in row), "out of range")
    return [[tuple(t) for d, *t in data if d == c] for c in range(r)]


def check_kts(v, u, rounds):
    """Check all classes, all pairs, and the induced subdesign on [0,u)."""
    need(3 <= u < v, "order of subsystem")
    need(len(rounds) == (v - 1) // 2, f"{v} class count")
    pairs = bytearray(v * v)
    inside = blocks = 0
    for i, row in enumerate(rounds):
        need(len(row) == v // 3, f"{v} class length")
        need(sorted(x for b in row for x in b) == list(range(v)), f"{v} class {i} partition")
        for t in row:
            need(len(t) == 3 and all(type(x) is int for x in t), "not an integer triple")
            count = sum(x < u for x in t)
            need(count != 2, f"{v} closure at {t}")
            inside += count == 3
            blocks += 1
            for a, b in combinations(sorted(t), 2):
                need(pairs[a * v + b] == 0, f"{v} repeated pair {(a,b)}")
                pairs[a * v + b] = 1
    need(all(pairs[a * v + b] == 1 for a, b in combinations(range(v), 2)), f"{v} missing pair")
    need(inside * 6 == u * (u - 1), f"{v} induced block count")
    return dict(
        design=f"KTS({v})",
        points=v,
        inner=u,
        rounds=len(rounds),
        blocks=blocks,
        pairs=blocks * 3,
        inner_pairs=inside * 3,
    )


def orbit(v, c, t):
    """Apply the six simultaneous permutations of points and classes."""

    def point(x, j, s):
        if x == 0:
            return 0
        if x < 7:
            b, z = divmod(x - 1, 3)
            return 1 + 3 * b + (j + s * z) % 3
        if x < 9:
            return x if s == 1 else 15 - x
        b, z = divmod(x - 9, 3)
        return 9 + 3 * (b if s == 1 else b ^ 1) + (j + s * z) % 3

    need(all(0 <= x < v for x in t) and 0 <= c < (v - 1) // 2, "orbit labels")
    return {
        (
            0 if c == 0 else 1 + 3 * ((c - 1) // 3) + (j + s * (c - 1)) % 3,
            tuple(sorted(point(x, j, s) for x in t)),
        )
        for j, s in product(range(3), (1, -1))
    }


def orbits(v):
    rows = read(v)
    check_kts(v, 7, rows)
    cells = {(c, tuple(sorted(t))) for c, row in enumerate(rows) for t in row}
    out = []
    while cells:
        c, t = min(cells)
        group = orbit(v, c, t)
        need(group <= cells, "missing orbit member")
        out.append((c, *t))
        cells.difference_update(group)
    return out


def fano_seeds():
    return "".join(
        str(v) + "\n" + "".join(" ".join(map(str, row)) + "\n" for row in orbits(v))
        for v in range(15, 46, 6)
    )


def order21():
    """The nine-point subsystem, distinct from the Fano example."""
    D = ["000", "102", "210", "201", "111", "222", "021"]
    perm = [0, 1, 3, 2, 4, 5, 6]
    rows = []
    for c in range(9):
        row = []
        for i in range(7):
            code = ("012", "120")[c] if c < 2 else D[(i - c + 2) % 7]
            row.append(tuple(3 * perm[(i + a) % 7] + int(z) for a, z in zip((0, 1, 3), code)))
        rows.append(row)
    rows.append([(x, x + 1, x + 2) for x in range(0, 21, 3)])
    need(rows == read(21, 9), "order 21 transcription")
    return rows


def four():
    """An ordinary frame on four groups of six obtained by inflation by three."""
    signs = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 0, 1)]
    rounds = []
    for i, s in enumerate(signs):
        groups = [j for j in range(4) if j != i]
        for j in range(3):
            rounds.append(
                [
                    tuple(
                        6 * a + 3 * (h ^ sign) + (z + b * j) % 3
                        for b, (a, sign) in enumerate(zip(groups, s))
                    )
                    for h, z in product(range(2), range(3))
                ]
            )
    return rounds


def grid(m, h):
    """Ordinary frame with m groups of six and one of 3h under Z_m x Z_3."""
    f = f"fano/grid-{m}-{h}.seed"
    base = table(f, [4] * (2 * m - 2 + 2 * h))
    out = [[] for _ in range(3 * m + 3 * h // 2)]

    def move(x, i, j):
        if x >= 6 * m:
            return x // 3 * 3 + (x + j) % 3
        return 6 * ((x // 6 + i) % m) + 3 * (x % 6 // 3) + (x + j) % 3

    for k, *t in base:
        need(0 <= k <= h // 2 and all(x < 6 * m + 3 * h for x in t), "grid range")
        for i, j in product(range(m), range(3)):
            c = 3 * (i if k == 0 else m + k - 1) + j
            out[c].append(tuple(move(x, i, j) for x in t))
    return out


def layer(m, extra=True):
    """A two-layer starter. Twelve optional fixed points form one extra group."""
    g = 3 if extra else 6
    L = g * m
    widths = [4] * (2 * m - 10) + [3] * 12 + [4] * 4 if extra else [4] * (4 * (m - 1))
    base = table(f"fano/ord-{m}-{int(not extra)}.seed", widths)
    out = [[] for _ in range(L + 6 * extra)]
    next_unused = 2 * L

    def move(x, j):
        if x >= 2 * L:
            return x
        y = (x + j) % L
        return 2 * g * (y % m) + g * (x // L) + y // m

    for k, *t in base:
        need(all(x < 2 * L for x in t) and k <= 3 and ((k == 1) == (len(t) == 2)), "layer range")
        if k == 1:
            t.append(next_unused)
            next_unused += 1
        for j in range(L):
            c = g * (j % m) + j // m if k < 2 else L + 3 * (k - 2) + j % 3
            out[c].append(tuple(move(x, j) for x in t))
    need(next_unused == 2 * L + 12 * extra, "unassigned fixed points")
    return out


def check_frame(widths, f):
    """widths count groups in units of six points."""
    holes = [i for i, t in enumerate(widths) for _ in range(3 * t)]
    groups = [i for i, t in enumerate(widths) for _ in range(6 * t)]
    need(len(f) == len(holes), "ordinary frame class count")
    pairs = set()
    for c, row in enumerate(f):
        need(
            sorted(x for b in row for x in b) == [x for x, g in enumerate(groups) if g != holes[c]],
            "ordinary frame partition",
        )
        for t in row:
            need(len(t) == 3, "ordinary frame block length")
            for x, y in combinations(sorted(t), 2):
                need(groups[x] != groups[y] and (x, y) not in pairs, "ordinary frame pair")
                pairs.add((x, y))
    need(
        all(
            ((x, y) in pairs) == (groups[x] != groups[y])
            for x, y in combinations(range(len(groups)), 2)
        ),
        "ordinary frame coverage",
    )


@lru_cache(maxsize=None)
def tile(m):
    f = {4: four, 5: recursive.five_small, 6: lambda: grid(5, 2)}[m]()
    check_frame([1] * m, f)
    return f


def master(n):
    if n <= 20:
        # TD(5,4) in F_2[w]/(w^2+w+1), retaining n-16 in its last group.
        groups = [list(range(4 * j, 4 * j + 4)) for j in range(4)] + [list(range(16, n))]
        rows = []
        for x, y in product(range(4), repeat=2):
            z = (0, 2, 3, 1)[y]
            cols = (x, y, x ^ y, x ^ z, x ^ y ^ z)
            rows.append([g[v] for g, v in zip(groups, cols) if v < len(g)])
    elif n == 21:
        groups, rows = recursive.td(5, 1, 0)
    else:
        groups, rows = recursive.td(*recursive.parameters(n))
    out = [[] for _ in range(3 * n)]
    for row in rows:

        def embed(x):
            return 6 * row[x // 6] + x % 6

        for i, blocks in enumerate(tile(len(row))):
            out[3 * row[i // 3] + i % 3].extend(tuple(embed(x) for x in t) for t in blocks)
    return [len(a) for a in groups], out


def normalize(n):
    """Return all classes except the shared triple. Its three labels come last."""
    if n == 1:
        f = check.complete([[], [], []], 1)
        return f[:-1] + [f[-1][:-1]]
    rows = build(n)
    v = 6 * n + 3
    c = next(i for i, row in enumerate(rows) if any(set(t) == {1, 2, 3} for t in row))
    labels = [0, 4, 5, 6] + list(range(7, v)) + [1, 2, 3]
    mp = {x: i for i, x in enumerate(labels)}
    out = []
    for i in [j for j in range(len(rows)) if j != c] + [c]:
        out.append([tuple(mp[x] for x in t) for t in rows[i] if set(t) != {1, 2, 3}])
    return out


def fill(widths, frame):
    n = sum(widths)
    check_frame(widths, frame)
    f = [list(row) for row in frame] + [[(6 * n, 6 * n + 1, 6 * n + 2)]]
    offset = 0
    chosen = None
    for w in widths:
        if w == 0:
            continue
        if chosen is None and w >= 2:
            chosen = 6 * offset

        def embed(x):
            return x + 6 * offset if x < 6 * w else 6 * n + (x - 6 * w)

        for c, row in enumerate(normalize(w)):
            f[-1 if c == 3 * w else 3 * offset + c].extend(tuple(embed(x) for x in t) for t in row)
        offset += w
    need(chosen is not None, "no distinguished filler")
    labels = [chosen, 6 * n, 6 * n + 1, 6 * n + 2, chosen + 1, chosen + 2, chosen + 3]
    labels += [x for x in range(6 * n) if x not in labels]
    mp = {x: i for i, x in enumerate(labels)}
    return [[tuple(mp[x] for x in t) for t in row] for row in f]


@lru_cache(maxsize=None)
def build(n):
    v = 6 * n + 3
    if n <= 7:
        f = read(v)
    elif n in (8, 10, 12):
        f = fill([2] * (n // 2), recursive.ingredient(n // 2))
    elif n in (9, 11):
        f = fill([1] * (n - 2) + [2], grid(n - 2, 4))
    elif n in (13, 15):
        f = fill([1] * (n - 2) + [2], layer(n - 2))
    elif n == 14:
        f = fill([2] * 7, layer(7, False))
    else:
        f = fill(*master(n))
    check_kts(v, 7, f)
    return f


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("v", type=int, nargs="*")
    parser.add_argument("--export", type=Path)
    parser.add_argument("--seeds", action="store_true")
    args = parser.parse_args()
    if args.seeds:
        print(fano_seeds(), end="")
        return
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    stats = []
    if not args.v:
        stats.append(check_kts(21, 9, order21()))
        stats.append(check_kts(9, 3, check.complete([[], [], []], 1)))
        for m in (4, 5, 6):
            tile(m)
    for v in args.v or [6 * n + 3 for n in list(range(2, 23)) + [27, 31, 43, 56, 89, 141]]:
        need(v >= 15 and v % 6 == 3, "need v >= 15 congruent to 3 modulo 6")
        f = build((v - 3) // 6)
        stats.append(check_kts(v, 7, f))
        if args.export:
            check.output_file(args.export / f"fano_{v}.csv", f)
    writer = csv.DictWriter(sys.stdout, fieldnames=stats[0], lineterminator="\n")
    writer.writeheader()
    writer.writerows(stats)


if __name__ == "__main__":
    try:
        main()
    except (Invalid, OSError, ValueError) as err:
        sys.exit(f"FAIL {err}")
