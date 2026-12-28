#!/usr/bin/env python3
"""Verify the new finite designs, orthogonal arrays, masks and interval cover."""

import argparse
import csv
import io
import itertools
import subprocess
import sys
from incidence import CrossCheck, check, inspect, serialize
from arrays import grid, degree, orders
from ingredients import holes, panels
from produce import readbank, groups
from ranges import root, BOUND, proofs, direct, PATS
from collections import Counter


def table(name, cols, records, write):
    buf = io.StringIO()
    out = csv.writer(buf, lineterminator="\n")
    out.writerow(cols.split())
    out.writerows(records)
    p = root / "indices" / (name + ".csv")
    raw = buf.getvalue().encode("ascii")
    if write:
        p.write_bytes(raw)
    check(p.read_bytes() == raw, f"{name} index mismatch")


def design_tables(v, write):
    A = []
    B = []
    pairs = []
    for i, batch in enumerate(groups(), 1):
        for v0, u, C in batch:
            result = v.test("direct", f"d{v0}_{u}", [v0], [u], C)
            m = (v0 - 3) // 6
            k = u // 6
            d = int(u % 6 == 3)
            pairs.append((m, k, d))
            A.append((m, k, d, v0, u, *result, f"Systems{i:02}"))
    check(pairs == direct(), "a direct design is missing or superfluous")
    table("direct", "m k delta v u rounds triples pairs inner_pairs module", A, write)
    print(
        "Direct totals",
        *(
            f"{k}={sum(x[j]for x in A)}"
            for j, k in enumerate(["rounds", "triples", "pairs", "inner_pairs"], 5)
        ),
        flush=True,
    )
    for key, (w, a, C) in panels.items():
        check(len(w) == len(a) and all(0 <= x <= 6 * n for x, n in zip(a, w)), "padding")
        W = [6 * x for x in w if x]
        M = [x for n, x in zip(w, a) if n]
        result = v.test("frame", key, W, M, C)
        B.append(
            (key, "frame", sum(W), sum(M), " ".join(map(str, W)), " ".join(map(str, M)), *result)
        )
    for key, (s, a, c, t, C) in holes.items():
        result = v.test("hole", key, [6 * s, c], [a, t], C)
        B.append((key, "hole", 6 * s + c, a + t, f"{6*s} {c}", f"{a} {t}", *result))
    table(
        "pieces",
        "key kind points marks group_sizes group_marks rounds triples pairs inner_pairs",
        B,
        write,
    )
    return set(pairs)


def auxiliary(write):
    T = []
    n = pairs = tests = 0
    for q in orders:
        R = grid(q)
        k = degree(q)
        U = set(itertools.product(range(q), repeat=2))
        check(len(R) == q * q and all(len(r) == k for r in R), "array size")
        for i, j in itertools.combinations(range(k), 2):
            check({(r[i], r[j]) for r in R} == U, "column pair")
            pairs += 1
        n += len(R)
        for label, S in sorted(PATS.items()):
            v, b, a = map(int, label.split("-"))
            if q != v:
                continue
            cnt = [m.bit_count() for m in S]
            check(len(S) == 5 and all(0 <= m < 2**q for m in S), "mask shape")
            check(cnt[4] == a and sum(cnt) == b, "mask count")
            hist = Counter(sum(m >> x & 1 for m, x in zip(S, r)) for r in R)
            check(hist[2] == 0, "two active cells")
            T.append((label, q, b, *S, *cnt, *(hist[j] for j in range(6))))
            tests += len(R)
    check(len(T) == len(PATS), "unverified mask")
    table(
        "masks",
        "key q k mask1 mask2 mask3 mask4 mask5 a1 a2 a3 a4 a5 n0 n1 n2 n3 n4 n5",
        T,
        write,
    )
    print(f"Arrays  {len(orders)} orders  {n} rows  {pairs} projections")
    print(f"Masks  {len(T)} patterns  {tests} row tests")


def cover(pairs, write):
    T = []
    used = Counter()
    L = proofs()
    targets = 0
    direct_cases = set()
    for (k, d), rules in sorted(L.items()):
        cur = 2 * k + d
        u = 6 * k + 62
        for l, h, r in rules:
            check(l <= cur <= h, "gap or superfluous interval")
            if r[0] == "direct":
                check(l == h and (l, k, d) in pairs, "unlisted schedule")
                direct_cases.add((l, k, d))
            T.append(
                (
                    k,
                    d,
                    6 * k + 1 + 2 * d,
                    cur,
                    min(h, u),
                    l,
                    h,
                    r[0],
                    *r[1:],
                    *([""] * (4 - len(r))),
                )
            )
            targets += min(u, h) - cur + 1
            cur = h + 1
            used[r[0]] += 1
        check(cur > u, f"upper gap {k} {d}")
    check(direct_cases == pairs and len(L) == 2 * (BOUND - 1), "certificate count")
    table(
        "intervals",
        "k delta u first_m last_m lower upper rule parameter1 parameter2 parameter3",
        T,
        write,
    )
    print(f"Cover  {len(L)} windows  {len(T)} intervals  {targets} admissible pairs of orders")
    print(" ".join(f"{k}={used[k]}" for k in sorted(used)))


def reject(v):
    import copy

    kind, label = "direct", "bad"
    bank = iter(readbank())
    w, u, C = next(bank)
    W, A = [w], [u]
    F = copy.deepcopy(C)
    F.pop()
    Y = copy.deepcopy(C)
    Y[0][0] = [0, 0, 0]
    Z = copy.deepcopy(C)
    Z[1] = Z[0]
    M = [[tuple((0 if x == u else u if x == 0 else x) for x in t) for t in R] for R in C]
    trials = [(kind, W, A, R) for R in (F, Y, Z, M)]
    s, a, c, t, P = holes["diamond1"]
    X = copy.deepcopy(P)
    X[0], X[-1] = X[-1], X[0]
    trials.append(("hole", [6 * s, c], [a, t], X))
    B, D, R = panels["u2n6"]
    K = copy.deepcopy(R)
    K[0], K[-1] = K[-1], K[0]
    trials.append(("frame", [6 * w for w in B], D, K))
    for i, (tag, W, A, B) in enumerate(trials):
        try:
            inspect(tag, label, W, A, B)
        except ValueError:
            pass
        else:
            raise ValueError(f"negative {i} accepted")
        if v.enable:
            p = subprocess.run(
                [str(v.tool)],
                input="".join(serialize(tag, label, W, A, B)),
                text=True,
                capture_output=True,
            )
            check(p.returncode != 0 and "FAIL" in p.stderr, f"negative {i} accepted by C++")
    print(f"Negative tests  {len(trials)} corrupt inputs rejected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--python-only", action="store_true")
    parser.add_argument("--write-indices", action="store_true")
    args = parser.parse_args()
    with CrossCheck(not args.python_only) as v:
        pairs = design_tables(v, args.write_indices)
        reject(v)
    auxiliary(args.write_indices)
    cover(pairs, args.write_indices)
    print("PASS  finite inputs and coverage indices")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as e:
        sys.exit(f"FAIL  {e}")
