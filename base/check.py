#!/usr/bin/env python3
"""Build and check the six exceptional frames in Dukes–Lamken, Theorem 3.6.

Python 3.10+ standard library. The point convention is group-major. In group
i the first g of 2g points are distinguished. A frame is a list of gn partial
classes indexed by g*i + j, 0 <= j < g, with hole i. A KTS extends this list
by one final class. No test in this file depends on Python 'assert'.
"""

from __future__ import annotations

import argparse
import csv
import sys
from itertools import combinations, permutations, product
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE / "certificates"
PRIMES = (83, 107, 139, 179)
EXCEPTIONS = (83, 87, 107, 111, 139, 179)
MAIN = (83, 107, 179)


class Invalid(ValueError):
    """The input, expanded design, or a proposed intermediate step failed."""


def need(test, message):
    if not test:
        raise Invalid(message)


def table(filename, widths):
    """Parse only the expected number of rows of unsigned decimal integers."""
    rows = (DATA / filename).read_text(encoding="ascii").splitlines()
    need(len(rows) == len(widths), f"{filename} has the wrong number of rows")
    result = []
    for i, (row, width) in enumerate(zip(rows, widths), 1):
        words = row.split()
        need(
            len(words) == width and all(w.isdecimal() and len(w) <= 6 for w in words),
            f"{filename}, row {i} is malformed",
        )
        result.append(tuple(map(int, words)))
    return result


def read_starter(g, n):
    """Check all four multiset equalities, including multiplicity."""
    modulus = g * n
    m = g * (n - 1) // 2
    file = f"found{n}.txt" if n in PRIMES and g == 3 else f"frames/cyc-{g}-{n}.txt"
    rows = table(file, [1] + [2] * m + [3] * (m // 3))
    need(rows[0] == (n,), f"wrong header in {file}")
    S, T = rows[1 : m + 1], rows[m + 1 :]
    D = [v for v in range(modulus) if v % n]
    need(sorted(v for row in S for v in row) == D, f"{file} endpoints")
    need(
        sorted([(x + y) % modulus for x, y in S] + [v for row in T for v in row]) == D,
        f"{file} sums and triples",
    )
    for name, blocks in (("pair", S), ("triple", T)):
        need(
            sorted((x - y) % modulus for row in blocks for x, y in permutations(row, 2)) == D,
            f"{file} ordered {name} differences",
        )
    return S, T


def cyclic(g, n):
    modulus = g * n
    if (g, n) == (6, 5):
        # A general (not necessarily strong) starter on two copies of Z_30.
        base = table("frames/adder5.txt", [3] * 16)
        need(all(0 <= v < 60 for t in base for v in t), "out of range in adder5")
    else:
        S, T = read_starter(g, n)
        base = T + [((s + t) % modulus, s + modulus, t + modulus) for s, t in S]

    def move(x, a):
        layer, value = divmod(x, modulus)
        j, i = divmod((value + a) % modulus, n)
        return 2 * g * i + g * layer + j

    return [
        [tuple(move(x, i + j * n) for x in t) for t in base] for i in range(n) for j in range(g)
    ]


def four():
    """A frame of type (6;12)^4, with two commuting permutations of order 3."""
    header, *base = table("frames/six4-C3.txt", [4] + [4] * 48)
    shift = header
    need(all(0 <= x < 3 for x in shift), "bad rotation header")
    need([r for r, *_ in base] == [i // 12 for i in range(48)], "bad seed class")
    need(all(0 <= x < 48 for _, *t in base for x in t), "bad four-group label")

    def move(x, t, j):
        b, y = divmod(x, 12)
        c, z = divmod(y, 3)
        if b == 3:
            z += t * shift[c]
        else:
            b = (b + t) % 3
        return 12 * b + 3 * c + (z + j) % 3

    return [
        [
            tuple(move(x, hole % 3, j) for x in block)
            for r, *block in base
            if r == 2 * (hole != 3) + b
        ]
        for hole in range(4)
        for b in range(2)
        for j in range(3)
    ]


def master(q, retained):
    """Five coordinates x,y,x+y,x+a*y,x+b*y. The last coordinate is truncated."""
    need((q, retained) in ((9, 7), (11, 11)), "unknown master design")

    def entry(x, y, col):
        if q == 11:
            return (x + (1 + col) * y) % q
        # F9 = F3[w]/(w^2+1); u + v*w has index u + 3*v.
        a, b = [(1, 0), (0, 1), (1, 1)][col]
        v, u = divmod(y, 3)
        return (x % 3 + a * u - b * v) % 3 + 3 * ((x // 3 + a * v + b * u) % 3)

    pairs = set()
    blocks = []
    for x, y in product(range(q), repeat=2):
        vals = [x, y] + [entry(x, y, i) for i in range(3)]
        row = tuple(i * q + v for i, v in enumerate(vals) if i < 4 or v < retained)
        for e in combinations(row, 2):
            need(e not in pairs, "repeated master pair")
            pairs.add(e)
        blocks.append(row)
    target = {(x, y) for x, y in combinations(range(4 * q + retained), 2) if x // q != y // q}
    need(pairs == target, "master is missing an intergroup pair")
    return blocks


def composite(n, ingredients):
    """Apply the weighted construction and fill the five large holes."""
    q, retained = {87: (9, 7), 111: (11, 11)}[n]
    out = [[] for _ in range(3 * n)]

    for row in master(q, retained):
        # An ingredient group of size 12 becomes two groups of size 6.
        # Its six omitted classes split into two sets of three.
        def embed(x):
            b, rem = divmod(x, 12)
            layer, label = divmod(rem, 6)
            return 12 * row[b] + 6 * (label // 3) + 3 * layer + label % 3

        for c, blocks in enumerate(ingredients[6, len(row)]):
            out[6 * row[c // 6] + c % 6].extend(tuple(embed(x) for x in t) for t in blocks)

    for i, size in enumerate([q] * 4 + [retained]):
        slots = list(range(2 * i * q, 2 * i * q + 2 * size)) + [n - 1]
        for c, blocks in enumerate(ingredients[3, 2 * size + 1]):
            out[3 * slots[c // 3] + c % 3].extend(
                tuple(6 * slots[x // 6] + x % 6 for x in t) for t in blocks
            )
    return out


def complete(frame, n):
    """Complete any checked (3;6)^n frame with the same three new points."""
    rounds = []
    for c, blocks in enumerate(frame):
        group, j = divmod(c, 3)
        bridge = [
            (6 * group + (j + k) % 3, 6 * group + 3 + (j - k) % 3, 6 * n + k) for k in range(3)
        ]
        rounds.append(blocks + bridge)
    rounds.append([(x, x + 1, x + 2) for x in range(0, 6 * n + 3, 3)])
    return rounds


def test_schedule(rounds, g, n, kts=False):
    """Direct incidence test. Visit every unordered pair including forbidden pairs."""
    need(not kts or g == 3, "the completion requires g=3")
    v = 2 * g * n + (3 if kts else 0)
    label = f"KTS({v})" if kts else f"frame ({g};{2*g})^{n}"
    need(len(rounds) == (v - 1) // 2 if kts else len(rounds) == g * n, f"{label} round count")
    inside = [x < 2 * g * n and x % (2 * g) < g for x in range(v)]
    pairs = bytearray(v * v)
    inside_pairs = 0
    count = 0
    for c, blocks in enumerate(rounds):
        hole = c // g
        expected = v if kts else v - 2 * g
        need(len(blocks) * 3 == expected, f"{label} class {c} length")
        used = bytearray(v)
        for block in blocks:
            need(len(block) == 3, f"{label} nontriple")
            for x in block:
                if type(x) is not int or x < 0 or x >= v or used[x]:
                    raise Invalid(f"{label} repeated or invalid point, class {c}, {block}")
                used[x] = 1
            if sum(inside[x] for x in block) == 2:
                raise Invalid(f"{label} subsystem not closed, class {c}, {block}")
            for x, y in combinations(sorted(block), 2):
                if pairs[x * v + y]:
                    raise Invalid(f"{label} repeated pair {(x,y)} in class {c}")
                pairs[x * v + y] = 1
                inside_pairs += inside[x] and inside[y]
                count += 1
        for x in range(v):
            if used[x] != (kts or x // (2 * g) != hole):
                raise Invalid(f"{label} wrong coverage of {x} in class {c}")
    for x, y in combinations(range(v), 2):
        if pairs[x * v + y] != (kts or x // (2 * g) != y // (2 * g)):
            raise Invalid(f"{label} wrong multiplicity for pair {(x,y)}")
    expected = (g * n) * (g * n - 1) // 2 if kts else n * (n - 1) * g * g // 2
    need(inside_pairs == expected, f"{label} subsystem pair count")
    return dict(
        design=label,
        points=v,
        inner=g * n,
        rounds=len(rounds),
        blocks=count // 3,
        pairs=count,
        inner_pairs=inside_pairs,
    )


def ingredients():
    small = {(6, 4): four(), (6, 5): cyclic(6, 5)}
    for n in (15, 19, 23):
        small[3, n] = cyclic(3, n)
    return small


def output_file(path, rounds):
    with path.open("w", encoding="ascii", newline="") as stream:
        writer = csv.writer(stream, lineterminator="\n")
        writer.writerow(["class", "x", "y", "z"])
        for c, blocks in enumerate(rounds):
            writer.writerows((c, *row) for row in blocks)


def run(directory=None):
    if directory is not None:
        directory.mkdir(parents=True, exist_ok=True)
    stats = []
    small = ingredients()
    for (g, n), rounds in small.items():
        stats.append(test_schedule(rounds, g, n))
    for n in EXCEPTIONS:
        frame = cyclic(3, n) if n in PRIMES else composite(n, small)
        stats.append(test_schedule(frame, 3, n))
        schedule = complete(frame, n)
        stats.append(test_schedule(schedule, 3, n, kts=True))
        if directory is not None:
            output_file(directory / f"frame_{n}.csv", frame)
            output_file(directory / f"kts_{6*n+3}.csv", schedule)
    return stats


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, help="write all 12 expanded schedules to CSV")
    args = parser.parse_args()
    stats = run(args.export)
    w = csv.DictWriter(sys.stdout, fieldnames=stats[0], lineterminator="\n")
    w.writeheader()
    w.writerows(stats)


if __name__ == "__main__":
    try:
        main()
    except (Invalid, OSError, ValueError) as err:
        sys.exit(f"FAIL {err}")
