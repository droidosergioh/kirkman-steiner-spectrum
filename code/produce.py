"""Read the binary schedules and regenerate the certificate modules."""

from pathlib import Path
import array
import sys
import itertools
import lzma
import struct

source = Path(__file__).resolve().parents[1] / "data" / "systems.xz"


def readbank():
    with lzma.open(source, "rb") as f:
        while True:
            data = f.read(4)
            if not data:
                return
            v, u = struct.unpack("<HH", data)
            if v < 3 or v % 6 != 3 or not (1 <= u < v):
                raise ValueError((v, u))
            n = v * (v - 1) // 2
            a = array.array("H" if v > 255 else "B")
            a.frombytes(f.read(n * a.itemsize))
            if len(a) != n:
                raise ValueError("truncated table")
            if sys.byteorder == "big":
                a.byteswap()
            triples = zip(*[iter(a)] * 3)
            yield v, u, [list(itertools.islice(triples, v // 3)) for _ in range((v - 1) // 2)]


header = """import Frames.Direct

namespace Frames.Bank
open Packed

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 96000000

"""


def number(X, chunk=196):
    if len(X) <= chunk:
        return hex(sum(u << (19 * i) for i, u in enumerate(X)))
    d = len(X) // 2
    return f"({number(X[:d],chunk)} + (\n    {number(X[d:],chunk)} <<< {d*19}))"


def reorder(v, cs, bits):
    r = (v - 1) // 2
    stride = 1 << bits
    step = stride // v

    def key(a, b):
        d = (b - a) % v
        return (d - 1) * v + a if d <= r else (v - d - 1) * v + b

    def val(t):
        a, b, c = t
        return [key(a, b), key(a, c), key(b, c)]

    # Order the three entries by the key on the opposite edge. This puts
    # triples with similar distances in the same extraction intervals.
    def ordered(t):
        a, b, c = [(key(t[(i + 1) % 3], t[(i + 2) % 3]), i) for i in range(3)]
        return [t[i] for x, i in sorted([a, b, c], reverse=True)]

    raw = [(j, ordered(t)) for j, L in enumerate(cs) for t in L]
    data = sorted(((j // step, tuple(k // stride for k in val(t)), j, t) for j, t in raw))
    cols = list(zip(*[(j, *t) for i, b, j, t in data]))

    def split(lst):
        groups = []
        idx = 0
        for g, l in itertools.groupby(lst):
            while g >= len(groups):
                groups.append([])
            count = sum(1 for _ in l)
            groups[g].append((idx, count))
            idx += count
        out = []
        a = 0
        for group in groups:
            b = a + sum(n for _, n in group)
            if not a < b <= a + stride:
                raise ValueError("inconsistent extraction stride")
            out.append((a, b, group))
            a = b
        if a != v * r:
            raise ValueError("total length mismatch")
        return out

    parts1 = split(i for k in range(3) for i, b, j, t in data)
    parts2 = split(b[k] for k in range(3) for i, b, j, t in data)
    return cols, parts1, parts2


def output(v, u, cs, chunk=196, bits=17):
    a = f"d{v}_{u}"
    L = []
    r = (v - 1) // 2
    if r * v <= 1 << bits:
        columns = list(zip(*[(j, *t) for j, R in enumerate(cs) for t in R]))
        parts1 = parts2 = [(0, v * r, None)]
    else:
        columns, parts1, parts2 = reorder(v, cs, bits)
    n = len(columns[0])

    def test(name, vec, parts):
        t = ""
        for i, (l, h, z) in enumerate(parts):
            label = f"{name}{i}_{a}"
            high = (h - l - 1).bit_length()
            src = f"({vec} {n} {v} {a})"
            if z is None:
                tar = f"descending {h}"
                proof = f"(Range.one {label} (by decide))"
            else:
                src = f"(gather {src} {z})"
                tar = f"interval {l} {h}"
                proof = f"(Range.slice {label} (by decide))"
            L.append(f"theorem {label} : sort {high} {src} = {tar} := by decide +kernel")
            t = f"(Range.connect {t} {proof})" if t else proof
        return t

    pa = test("par", "rounds", parts1)
    ed = test("all", "distances", parts2)
    cols = ",\n    ".join(number(c, chunk) for c in columns)
    pr = "\n".join(L)
    return f"""def {a} : Table.Data :=
  ⟨{cols}⟩

theorem ok_{a} : sound {n} {v} {r} {u} {a} := by decide +kernel
{pr}

theorem case_{a} : ExistsKTS {v} {u} :=
  direct ok_{a}
    {pa}
    {ed}
    (by decide) (by decide) (by decide)

"""


def groups(limit=155000):
    batch = []
    total = 0
    for v, u, cs in readbank():
        n = v * (v - 1) // 6
        if total + n > limit and batch:
            yield batch
            total = 0
            batch = []
        batch.append((v, u, cs))
        total += n
    if batch:
        yield batch


def generate(folder):
    folder = Path(folder)
    folder.mkdir(exist_ok=True, parents=True)
    for i, group in enumerate(groups(), 1):
        name = f"Systems{i:02}"
        code = header + "".join(output(v, u, cs) for v, u, cs in group) + "end Frames.Bank\n"
        (folder / f"{name}.lean").write_text(code)
        print(name, len(group), len(code), flush=True)


if __name__ == "__main__":
    generate(sys.argv[1] if len(sys.argv) > 1 else source.parents[1] / "formal" / "Frames")
