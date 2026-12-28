"""Select the induction rule and allocate integer weights.

Here v=6m+3 and u=6k+1+2*delta. A cell (d,e) supplies 6d private
points, of which 6e are marked. The common set c is in individual points.
"""

from functools import lru_cache
from dataclasses import dataclass
from math import gcd
from ranges import table, PATS, BOUND, CORE, grid
from incidence import check


def next_grid(n):
    return next(i for i in range(n, n + 4) if gcd(i, 6) == 1)


@lru_cache(maxsize=400)
def finite(k, delta):
    return table(k, delta)


def choose(m, k, delta):
    """The same order of cases as in Embedding.step and Outer.lean."""
    if k == 0:
        return ("tiny",)
    if m >= 6 * k + 63:
        return ("end", next_grid((2 * m + 15) // 15))
    if k < BOUND:
        return next(r for lo, hi, r in finite(k, delta) if lo <= m <= hi)
    q = next_grid(k // 4 - 3)
    if m <= 13 * q + delta:
        return "six", q
    if m <= 16 * q:
        return "four3", q
    if m <= 4 * k + 66:
        return "tri3", next_grid(max((k + 3) // 4, (m + 15) // 16))
    return "tri4", next_grid(max((k + 3) // 4, (m + 20) // 21))


def distribute(n, s, a, b):
    """Split s among n slots in [a,b]."""
    check(0 <= a <= b and n >= 0 and a * n <= s <= b * n, "weight allocation")
    if a == b:
        return [a] * n
    x, t = divmod(s - a * n, b - a)
    return [b] * x + ([a + t] if t else []) + [a] * (n - x - (t > 0))


def skip_one(n, s):
    t = (s + 4) // 5
    check(s != 1 and t <= n, "jump allocation")
    return distribute(t, s, 2, 5) + [0] * (n - t)


def pure(d, n, s):
    if d == 2:
        return distribute(n, s, 1, 3)
    if d == 3:
        return distribute(n, s, 0, 4)
    if d == 4:
        return skip_one(n, s)
    raise ValueError("unsupported weight")


def fixed(q, d, k):
    check(0 <= k <= q, "flags")
    return [(d, 1)] * k + [(d, 0)] * (q - k)


def column(d, q, r, s, j=0):
    """The variable fifth column. The six-column version also uses d=2."""
    check(0 <= r <= q, "variable column")
    if d == 5:
        B = distribute(j, s - 5 * r, 4, 5) + [0] * (q - r - j)
        return [(5, 1)] * r + [(w, 0) for w in B]
    high = 3 if d == 2 else 4
    x = min(high * r, s)
    if d == 4 and s - x == 1:
        x -= 1
    A = distribute(r, x, 2, high)
    B = skip_one(q - r, s - x) if d == 4 else distribute(q - r, s - x, 0, high)
    return [(w, 1) for w in A] + [(w, 0) for w in B]


def selected(q, k, d, base):
    masks = PATS[k]
    check(len(masks) == 5, "mask width")
    cols = [[(d, (mask >> x) & 1) for x in range(q)] for mask in masks[:4]]
    r = masks[4].bit_count()
    weights = iter(pure(d, q - r, base - d * r))
    cols.append([(d, 1) if masks[4] >> x & 1 else (next(weights), 0) for x in range(q)])
    return cols


@dataclass
class Profile:
    q: int
    cols: list
    scale: int
    W: list
    A: list
    c: int
    last: int


def allocate(m, k, delta, rule):
    """Return column weights, totals, hole order and the full group index."""
    tag = rule[0]
    q = rule[1] if tag != "mark" else int(rule[1].split("-")[0])
    c = 3
    last = 4
    scale = 1
    if tag == "mark":
        key, d = rule[1:]
        cols = selected(q, key, d, m - 4 * d * q)
    elif tag == "tail":
        c = 9
        cols = [fixed(q, 2, q)] * 4 + [column(2, q, 0, m - 8 * q - 1)]
    elif tag == "end":
        last = 5
        if m <= 7 * q + 1:
            c = 9
        else:
            check(q % 2 == 1, "odd grid required")
            c = 3 * q
        w = m - 5 * q - (c - 3) // 6
        cols = [fixed(q, 1, 0)] * 5 + [[(i, 0) for i in distribute(q, w, 0, 2)]]
    elif tag == "inter":
        j, i = rule[2:]
        r = k - 4 * q
        cols = [fixed(q, 3, q)] * 4
        cols += [fixed(r + j, 3, r) + [(0, 0)] * (q - r - j), [(2, 0)] * i + [(0, 0)] * (q - i)]
    elif tag == "six" and k > 5 * q:
        c = 6 * delta + 3
        last = 5
        cols = [fixed(q, 2, q)] * 5 + [column(2, q, k - 5 * q, m - 10 * q - delta)]
    elif tag == "six" and m > 11 * q + delta:
        c = 6 * delta + 3
        cols = [fixed(q, 2, q)] * 4 + [fixed(q, 2, k - 4 * q)]
        cols += [[(x, 0) for x in distribute(q, m - 10 * q - delta, 1, 3)]]
    else:
        d = 2 if tag == "six" else int(tag[-1])
        if d == 6:
            y, j = rule[2:]
            scale = 3
            d = 2
            c = 6 * j + 3
        else:
            if d == 2:
                c = 6 * delta + 3
            y = m - 4 * d * q - (c - 3) // 6
        if tag.startswith("tri"):
            last = 3
            cols = [fixed(q, d, q)] * 3 + [
                fixed(q, d, k - 3 * q),
                [(w, 0) for w in pure(d, q, y)],
            ]
        else:
            cols = [fixed(q, d, q)] * 4 + [column(d, q, k - 4 * q, y, rule[2] if d == 5 else 0)]
    check(grid(q, len(cols)) and all(len(C) == q for C in cols), "grid size")
    W = [scale * sum(x for x, _ in C) for C in cols]
    A = [sum(e for _, e in C) for C in cols]
    if tag in ("tail", "end"):
        A = [0] * len(W)
        A[last] = k
    check(sum(W) + (c - 3) // 6 == m and sum(A) == k, "profile totals")
    check(all(0 <= a <= w for w, a in zip(W, A)), "profile marks")
    z = (c - 3) // 6
    for i, (w, a) in enumerate(zip(W, A)):
        check(w + z < m, "induction order")
        if i == last or c == 3:
            check(2 * a + delta <= w + z or a == w == z == 0, "smaller pair")
        elif c == 9:
            check(
                (a == 0 and (w == 0 or w >= 3)) or (delta == 1 and w == 2 * a and a >= 2),
                "nine-point part",
            )
        elif tag == "end":
            check(a == 0 and w == q and c == 3 * q, "Cartesian part")
        else:
            check(
                c == 15 and ((a in CORE and w == 6 * a) or (a == 0 and w in (15, 24, 42))),
                "fifteen-point part",
            )
    return Profile(q, cols, scale, W, A, c, last)


def split_nine(n):
    """Sizes used by the unmarked nine-point construction."""
    check(n >= 23, "nine split")
    if n <= 54:
        q = 5 if n <= 30 else 7 if n <= 42 else 9
    else:
        m = (n - 3) // 4
        q = m - 1 if m % 6 == 0 else m if m % 6 == 5 else m // 6 * 6 + 1
    s = 0 if n <= 5 * q else 3 if n <= 5 * q + 3 else n - 5 * q
    r = n - 4 * q - s
    check(q >= 5 and grid(q, 6) and 3 <= r <= q and (s == 0 or 3 <= s <= q), "nine widths")
    return q, r, s
