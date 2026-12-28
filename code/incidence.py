"""Independent of Lean and of the recursive construction. Standard library only."""

import subprocess
from collections import Counter
from pathlib import Path
from itertools import combinations
import tempfile


def check(ok, why):
    if not ok:
        raise ValueError(why)


def layout(kind, W, A):
    v = sum(W)
    check(all(type(x) is int and x > 0 for x in W), "invalid group size")
    check(len(W) == len(A) and all(type(x) is int and 0 <= x <= n for n, x in zip(W, A)), "marks")
    if kind == "frame":
        check(len(W) >= 4 and all(x % 2 == 0 for x in W), "frame sizes")
        total = sum(i * j for i, j in combinations(W, 2))
        inner = sum(i * j for i, j in combinations(A, 2))
    elif kind == "hole":
        check(len(W) == 2 and W[0] % 6 == 0 and W[1] % 6 == 3, "hole and private sizes")
        total = W[0] * (W[0] - 1) // 2 + W[0] * W[1]
        inner = A[0] * (A[0] - 1) // 2 + A[0] * A[1]
    else:
        check(kind in ("direct", "base", "built") and len(W) == 1, "kind")
        check(v % 6 == 3 and A[0] % 6 in (1, 3) and 2 * A[0] < v, "full orders")
        total = v * (v - 1) // 2
        inner = A[0] * (A[0] - 1) // 2
    return total, inner


def inspect(kind, label, W, A, C):
    """Check all unordered pairs by uniqueness, permitted positions and count."""
    total, inner = layout(kind, W, A)
    v = sum(W)
    check(len(C) == v // 2, f"{label} number of classes")
    mark = bytearray(j < x for n, x in zip(W, A) for j in range(n))
    omit = []
    start = 0
    for i, w in enumerate(W):
        miss = (start, start + w) if kind == "frame" or (kind == "hole" and i == 1) else (0, 0)
        omit.extend([miss] * (w // 2))
        start += w
    seen = bytearray(v * v)
    inside = blocks = 0
    group = [i for i, n in enumerate(W) for _ in range(n)]
    frame = kind == "frame"
    hole = kind == "hole"
    for i, (R, (l, h)) in enumerate(zip(C, omit)):
        check(3 * len(R) == v + l - h, f"{label} class {i} length")
        used = bytearray(v)
        for T in R:
            if len(T) != 3:
                raise ValueError(f"{label} malformed triple")
            for x in T:
                if type(x) is not int or x < 0 or x >= v or l <= x < h or used[x]:
                    raise ValueError(f"{label} partition, class {i}, triple {T}")
                used[x] = 1
            x, y, z = sorted(T)
            c = mark[x] + mark[y] + mark[z]
            if c == 2:
                raise ValueError(f"{label} has two marks in {T}")
            inside += c == 3
            if frame and (group[x] == group[y] or group[y] == group[z]):
                raise ValueError(f"{label} same group in {T}")
            if hole and y >= W[0]:
                raise ValueError(f"{label} two hole points in {T}")
            p = x * v + y
            r = x * v + z
            s = y * v + z
            if seen[p] or seen[r] or seen[s]:
                raise ValueError(f"{label} repeated pair, class {i}, triple {T}")
            seen[p] = seen[r] = seen[s] = 1
            blocks += 1
    check(3 * blocks == total and 3 * inside == inner, f"{label} pair totals")
    return len(C), blocks, total, inner


def check_schedule(v, u, C):
    return inspect("built", f"KTS({v},{u})", [v], [u], C)


def serialize(kind, label, W, A, C):
    yield f"{kind} {label} {len(W)} " + " ".join(str(x) for x in [*W, *A]) + "\n"
    for R in C:
        yield str(len(R)) + " " + " ".join(str(x) for T in R for x in T) + "\n"


class CrossCheck:
    """Compare the second checker's counts with Python. Use as a context manager."""

    def __init__(self, enabled=True):
        self.by = Counter()
        self.sums = Counter()
        self.labels = set()
        self.enable = enabled

    def __enter__(self):
        if self.enable:
            self.work = tempfile.TemporaryDirectory()
            self.tool = Path(self.work.name) / "check"
            src = Path(__file__).with_name("audit_inc.cpp")
            subprocess.run(
                ["c++", "-std=c++17", "-Wall", "-Wextra", "-O3", str(src), "-o", str(self.tool)],
                check=True,
            )
            self.p = subprocess.Popen(
                [str(self.tool)], text=True, stdin=subprocess.PIPE, stdout=subprocess.PIPE
            )
        return self

    def test(self, kind, label, W, A, C):
        check(label not in self.labels, "repeated name")
        self.labels.add(label)
        record = inspect(kind, label, W, A, C)
        self.by[kind] += 1
        self.sums[kind] += record[2]
        if self.enable:
            self.p.stdin.writelines(serialize(kind, label, W, A, C))
        return record

    def __exit__(self, typ, value, tb):
        text = "\n".join(
            f"{k}  {n} designs  {self.sums[k]} pairs" for k, n in sorted(self.by.items())
        )
        text += f"\nTotal  {sum(self.by.values())} designs  {sum(self.sums.values())} pairs"
        if self.enable:
            try:
                self.p.stdin.close()
                reply = self.p.stdout.read().strip()
                ret = self.p.wait()
                if typ is None:
                    check(ret == 0 and text == reply, "C++ counts disagree")
            finally:
                self.p.stdout.close()
                self.work.cleanup()
        if typ is None:
            print("Python and C++ agree" if self.enable else "Python only")
            print(text, flush=True)
