#!/usr/bin/env python3
"""Construct a Kirkman triple system on v points with a closed set of size u.

Use python3 code/build.py 501 249 --export example.csv --trace
All labels, including rounds, start at zero. Labels less than u are marked.
Requires Python 3.10+ and the data supplied with this paper.
"""

import argparse
import csv
import lzma
import struct
import sys
from pathlib import Path
from functools import lru_cache
from arrays import row as gridrow
from incidence import check, check_schedule
from scheme import choose, allocate, split_nine
from ingredients import root, panels, holes

sys.path.insert(0, str(root / "base"))
from check import complete
import maximum
import fano
import recursive


@lru_cache(maxsize=1)
def bank():
    """Decompress once. Store only offsets until a design is requested."""
    raw = lzma.decompress((root / "data" / "systems.xz").read_bytes())
    index = {}
    p = 0
    while p < len(raw):
        v, u = struct.unpack_from("<HH", raw, p)
        p += 4
        check(v % 6 == 3 and v >= 3 and (v, u) not in index, "system bank header")
        index[v, u] = p
        p += v * (v - 1) // 2 * (1 if v <= 255 else 2)
    check(p == len(raw), "system bank length")
    return raw, index


def lookup(v, u):
    raw, index = bank()
    p = index[v, u]
    fmt = f"<{v}" + ("B" if v <= 255 else "H")
    out = []
    for _ in range(v // 2):
        X = struct.unpack_from(fmt, raw, p)
        p += struct.calcsize(fmt)
        out.append(list(zip(X[::3], X[1::3], X[2::3])))
    return out


def relabel(P, labels):
    return [[(labels[x], labels[y], labels[z]) for x, y, z in L] for L in P]


def permutation(order):
    result = [0] * len(order)
    for i, x in enumerate(order):
        result[x] = i
    return result


def tiny(v, t):
    """Also permit a full set of three in the base filling."""
    if v == 3:
        return [[(0, 1, 2)]]
    _, P = maximum.maximum(v)
    if t == 1:
        return P
    T = set(P[0][0])
    return relabel(P, permutation(sorted(range(v), key=lambda x: x not in T)))


def put_last(P, v, H):
    """P is marked by an initial interval. Place H after the private points."""
    return relabel(P, permutation(sorted(range(v), key=lambda x: x in H)))


def part3(P, v, u, t):
    """Move a suitable block to the end and remove just that block."""
    j, T = next((j, T) for j, L in enumerate(P) for T in L if sum(x < u for x in T) == t)
    Q = [L for i, L in enumerate(P) if i != j] + [[R for R in P[j] if R != T]]
    return put_last(Q, v, set(T))


def final_group(P, v, u, t, c):
    """The last group is full. The common set merely has to meet the marks in t points."""
    H = set(range(u - t, u)) | set(range(v - c + t, v))
    check(len(H) == c and sum(x < u for x in H) == t, "last group")
    return put_last(P, v, H)


def cartesian(P, full):
    """Three copies each of size v. For a hole omit the last internal copy."""
    v = 3 * len(P[0])
    Q = [[(x, v + (x + i) % v, 2 * v + (x + 2 * i) % v) for x in range(v)] for i in range(v)]
    offsets = (0, v, 2 * v) if full else (0, v)
    Q.extend([(x + h, y + h, z + h) for h in offsets for x, y, z in R] for R in P)
    return Q


def core9(q):
    """A frame on 2q+1 groups of six. Omit the last group with three new points."""
    n = 2 * q + 1
    C = complete(recursive.build(n), n)
    h = 12 * q
    Q = [[T for T in L if min(T) < h] for L in C]
    labels = [(x % 6 // 3) * (6 * q) + 3 * (x // 6) + x % 3 for x in range(h)] + list(
        range(h, h + 9)
    )
    return relabel(Q, labels)


def inflate(P, W):
    """Tripling a frame preserves its previous marked points in layer zero."""
    scale = []
    s = 0
    for w in W:
        n = 6 * w
        scale.extend((s + x, s + n + x, s + 2 * n + x) for x in range(n))
        s += 3 * n
    return [
        [
            (scale[x][i], scale[y][(i + j) % 3], scale[z][(i + 2 * j) % 3])
            for x, y, z in L
            for i in range(3)
        ]
        for L in P
        for j in range(3)
    ]


def row_index():
    exact = {}
    pure = {}
    for name, (W, A, P) in panels.items():
        if name.startswith("core"):
            continue
        cols = tuple((w, a // 6) for w, a in zip(W, A) if w)
        check(all(a in (0, 6) for a in A), "unexpected cell marks")
        exact[tuple(sorted(cols))] = (name, cols)
        pure[tuple(sorted(w for w, _ in cols))] = (name, cols)
    return exact, pure


EXACT, PURE = row_index()


@lru_cache(maxsize=1024)
def recipe(cells):
    """Find a tabulated row, allowing permutation of groups or marking just one group."""
    want = {i: p for i, p in enumerate(cells) if p[0]}
    check(all(0 <= a <= w and a <= 1 for w, a in cells), "invalid cell")
    single = sum(a for _, a in cells) <= 1
    if single:
        name, src = PURE[tuple(sorted(w for w, _ in want.values()))]
    else:
        name, src = EXACT[tuple(sorted(want.values()))]
    order = []
    for d, e in src:
        i = next(i for i, (w, a) in want.items() if w == d and (single or e == a))
        order.append(i)
        del want[i]
    check(not want, "row shape")
    return name, tuple(order)


def frame(q, cols):
    """Arrange the row frames on disjoint cells of the weighted array."""
    names = []
    offset = 0
    for C in cols:
        W = sum(6 * w for w, _ in C)
        marked = offset
        unmarked = offset + sum(6 * a for _, a in C)
        cells = []
        for w, a in C:
            high = unmarked + 6 * (w - a)
            cells.append(list(range(marked, marked + 6 * a)) + list(range(unmarked, high)))
            marked += 6 * a
            unmarked = high
        names.append(cells)
        offset += W
    out = [[] for _ in range(offset // 2)]
    for x in range(q):
        for y in range(q):
            t = gridrow(q, x, y)
            spec = tuple(C[z] for C, z in zip(cols, t))
            key, order = recipe(spec)
            label = [p for i in order for p in names[i][t[i]]]
            # Cell label maps preserve consecutive pairs (2j,2j+1).
            # The round missing this cell is indexed by the pair.
            for j, L in enumerate(panels[key][2]):
                target = out[label[2 * j] // 2]
                target.extend((label[a], label[b], label[c]) for a, b, c in L)
    return out


def merge(W, A, F, c, groups, t=0, full=False):
    """Fill the private groups, sharing c points. Move private marks to the front."""
    n = sum(W) * 6
    m = sum(A) * 6
    check(len(F) == n // 2 and len(W) == len(A) == len(groups), "merge counts")
    names = []
    s = 0
    r = m + (t if full else 0)
    for w, a in zip(W, A):
        names.extend(range(s, s + 6 * a))
        s += 6 * a
        names.extend(range(r, r + 6 * (w - a)))
        r += 6 * (w - a)
    common = list(range(m, m + t)) + list(range(n + t, n + c)) if full else list(range(n, n + c))
    P = relabel(F, names) + [[] for _ in range(c // 2)]
    offset = 0
    for w, H in zip(W, groups):
        check(len(H) == 3 * w + c // 2, "filling class count")
        labels = names[offset : offset + 6 * w] + common
        for j, L in enumerate(H):
            r = offset // 2 + j if j < 3 * w else n // 2 + j - 3 * w
            P[r].extend((labels[x], labels[y], labels[z]) for x, y, z in L)
        offset += 6 * w
    return P


def pure9(n, cache):
    """Leave a hole of nine points and no private marks."""
    if n in cache:
        return cache[n]
    if n == 0:
        P = [[] for _ in range(4)]
    elif n % 2 == 0:
        P = core9(n // 2)
    elif n < 23:
        P = holes["nine" + str(n)][-1]
    else:
        q, r, s = split_nine(n)
        W = [q] * 4 + [r, s]
        cols = [[(1, 0)] * w + [(0, 0)] * (q - w) for w in W]
        G = [pure9(w, cache) for w in W]
        P = merge(W, [0] * 6, frame(q, cols), 9, G)
    cache[n] = P
    return P


def core15(q, t):
    """The scaled uniform core with a fifteen-point hole."""
    F = inflate(panels["core" + str(q)][2], [2] * q)
    G = [holes["diamond" + str(t)][-1]] * q
    return merge([6] * q, [1] * q, F, 15, G)


def build(v, u, *, trace=None):
    """Return a list of rounds. Always verify the result before returning it."""
    check(
        type(v) is int
        and type(u) is int
        and u >= 1
        and v % 6 == 3
        and u % 6 in (1, 3)
        and 2 * u + 1 <= v,
        "require v=3 mod 6, positive u=1 or 3 mod 6 and v>=2u+1",
    )
    delta = int(u % 6 == 3)
    t = 1 + 2 * delta
    nines = {}
    systems = {}
    parts = {}

    def partial(w, a, c, outer):
        key = w, a, c
        if key in parts:
            return parts[key]
        if w == 0:
            G = [[] for _ in range(c // 2)]
        elif c == 3:
            G = part3(solve(w, a), 6 * w + 3, 6 * a + t, t)
        elif c == 9:
            G = core9(a) if a else pure9(w, nines)
        elif outer == "end":
            G = cartesian(tiny(c, 1), False)
        elif c == 15:
            G = core15(a, t) if a else holes["white" + str(w // 3)][-1]
        else:
            raise ValueError("unknown filling")
        parts[key] = G
        return G

    def solve(m, k):
        if (m, k) in systems:
            return systems[m, k]
        x = 6 * m + 3
        y = 6 * k + t
        rule = choose(m, k, delta)
        tag = rule[0]
        if trace is not None:
            trace.append((x, y, *rule))
        if tag == "tiny":
            P = tiny(x, t)
        elif tag == "direct":
            P = lookup(x, y)
        elif tag == "max":
            a, P = maximum.maximum(x)
            check(a == y, "incorrect extremal order")
        elif tag == "fano":
            P = fano.build(m)
        elif tag == "trip":
            P = cartesian(solve(rule[1], k), True)
        else:
            S = allocate(m, k, delta, rule)
            c = S.c
            G = []
            for j, (w, a) in enumerate(zip(S.W, S.A)):
                if j == S.last:
                    H = solve(w + (c - 3) // 6, a)
                    G.append(final_group(H, 6 * w + c, 6 * a + t, t, c))
                else:
                    G.append(partial(w, a, c, tag))
            F = frame(S.q, S.cols)
            if S.scale == 3:
                F = inflate(F, [w // 3 for w in S.W])
            P = merge(S.W, S.A, F, c, G, t, True)
        systems[m, k] = P
        return P

    try:
        answer = solve(v // 6, u // 6)
        check_schedule(v, u, answer)
        return answer
    finally:
        nines.clear()
        parts.clear()
        systems.clear()
        fano.build.cache_clear()
        recursive.build.cache_clear()


def write_csv(path, P):
    with open(path, "w", encoding="ascii", newline="") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(("round", "x", "y", "z"))
        out.writerows((i, *T) for i, L in enumerate(P) for T in L)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("v", type=int)
    parser.add_argument("u", type=int)
    parser.add_argument("--export", type=Path, help="write CSV with columns round,x,y,z")
    parser.add_argument("--trace", action="store_true", help="show the recursive choices")
    args = parser.parse_args()
    log = [] if args.trace else None
    v, u = args.v, args.u
    P = build(v, u, trace=log)
    if log is not None:
        for x, y, *r in log:
            print(f"({x},{y})", *r)
    if args.export:
        write_csv(args.export, P)
    print(
        f"PASS  v={v} u={u} rounds={len(P)} triples={sum(map(len,P))} pairs={v*(v-1)//2} inner_pairs={u*(u-1)//2}"
    )


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as exc:
        sys.exit(f"FAIL  {exc}")
