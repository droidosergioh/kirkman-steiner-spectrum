"""Integer parameters for the embedding theorem. No external packages."""

from pathlib import Path
from math import gcd
from collections import Counter, defaultdict
import json

root = Path(__file__).resolve().parents[1]
PATS = json.loads((root / "data" / "patterns.json").read_text())
# Only these auxiliary grid sizes need tabulated orthogonal arrays.
SMALL5 = (4, 8, 9, 12, 14, 15, 20, 27)
SMALL6 = (8, 9, 12, 14, 15, 27)
CORE = (4, 5, 7, 8, 9, 11, 12, 13, 14, 17, 23, 25)
BOUND = 155


def grid(q, cols=6):
    return q >= 4 and (gcd(q, 6) == 1 or q in (SMALL6 if cols == 6 else SMALL5))


def basics(k, d, U):
    L = 2 * k + d
    yield L, L, ("max",)
    if k == 1 and d == 0:
        yield 2, U, ("fano",)
    for q in range(U // 5, 3, -1):
        if not grid(q, 5):
            continue
        yield 8 * q + L, 11 * q + 1, ("tail", q)
        if 3 * q <= k <= 4 * q:
            yield 9 * q + d, 11 * q + d, ("tri2", q)
            yield 12 * q, 16 * q, ("tri3", q)
            yield 16 * q + 2, 21 * q, ("tri4", q)
        if 4 * q <= k <= 5 * q:
            r = k - 4 * q
            yield L, 11 * q + d, ("four2", q)
            yield L + 4 * q, 16 * q, ("four3", q)
            yield L + 8 * q + (2 if k == 4 * q else 0), 25 * q - k, ("four4", q)
            for j in range(q - r + 1):
                yield 20 * q + 5 * r + 4 * j, 20 * q + 5 * r + 5 * j, ("four5", q, j)
        if not grid(q):
            continue
        if 4 * q <= k <= 6 * q:
            yield L, 13 * q + d, ("six", q)
        yield 5 * q + L, 7 * q + (q // 2 if q % 2 else 1), ("end", q)
        if 4 * q <= k <= 5 * q:
            r = k - 4 * q
            for j in range(q - r + 1):
                for i in range(q + 1):
                    m = 12 * q + 3 * (r + j) + 2 * i
                    yield m, m, ("inter", q, j, i)
    for j in range(L, U // 3 + 1):
        yield 3 * j + 1, 3 * j + 1, ("trip", j)
    for key, F in PATS.items():
        q, index, _ = map(int, key.split("-"))
        if k != index:
            continue
        e = [i.bit_count() for i in F]
        a = e[4]
        for h in (2, 3, 4):
            if any(2 * j + d > q * h for j in e[:4]):
                continue
            base = 4 * q * h + h * a
            code = "mark", key, h
            if h == 2:
                yield base + q - a, base + 3 * (q - a), code
            elif h == 3:
                yield base, base + 4 * (q - a), code
            else:
                yield base, base, code
                yield base + 2, base + 5 * (q - a), code


def largecells(k, d, U):
    for q in CORE:
        if not grid(q, 5):
            continue
        if 4 * q <= k <= 5 * q:
            for y in range(2 * (k - 4 * q), 3 * q + 1):
                for j in (0, 2):
                    m = 24 * q + 3 * y + j
                    yield m, m, ("four6", q, y, j)
        if q in (4, 5, 8) and 3 * q <= k <= 4 * q:
            for y in range(q, 3 * q + 1):
                for j in (0, 2):
                    if j == 2 and y not in (5, 8, 14):
                        continue
                    m = 24 * q + 3 * y + j
                    yield m, m, ("tri6", q, y, j)


def ranges(k, d, U):
    for g in (basics, largecells):
        for l, h, r in g(k, d, U):
            if l <= h and l <= U:
                yield l, h, r


def block(x, y):
    if x > y:
        return 0
    return (1 << (y + 1)) - (1 << x)


def holes(k, d, U):
    M = block(2 * k + d, U)
    for l, h, r in ranges(k, d, U):
        M &= ~block(l, h)
    while M:
        i = M & -M
        yield i.bit_length() - 1
        M -= i


def direct(up=BOUND):
    return sorted(
        (m, k, d) for k in range(1, up) for d in range(2) for m in holes(k, d, 6 * k + 62)
    )


def table(k, d):
    L = 2 * k + d
    U = 6 * k + 62
    opts = sorted(ranges(k, d, U), key=lambda p: p[0])
    i = 0
    ans = []
    rank = {
        rule: j
        for j, rule in enumerate(
            (
                "fano",
                "max",
                "six",
                "four2",
                "tri2",
                "tri3",
                "tri4",
                "four3",
                "end",
                "tail",
                "four4",
                "four5",
                "trip",
                "inter",
                "mark",
                "four6",
                "tri6",
            )
        )
    }
    while L <= U:
        h = L - 1
        best = None
        while i < len(opts) and opts[i][0] <= L:
            x, y, r = opts[i]
            i += 1
            if y > h or y == h and best and rank[r[0]] < rank[best[-1][0]]:
                best = x, y, r
                h = y
        if best is None:
            best = L, L, ("direct",)
            h = L
        ans.append(best)
        L = h + 1
    return ans


def proofs():
    return {(k, d): table(k, d) for d in range(2) for k in range(1, BOUND)}


if __name__ == "__main__":
    X = direct()
    print("direct", len(X), "blocks", sum((6 * m + 3) * (6 * m + 2) // 6 for m, k, d in X))
    used = defaultdict(set)
    cnt = Counter()
    for seq in proofs().values():
        for l, h, r in seq:
            cnt[r[0]] += 1
            if len(r) > 1:
                used[r[0]].add(r[1])
    print(cnt)
    for name in ("mark", "four6", "tri6", "end", "six", "inter", "four4", "four5"):
        print(name, sorted(used[name]))
