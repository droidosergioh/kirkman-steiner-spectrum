"""Small orthogonal arrays for grid constructions.

The four MOLS each of orders 12, 14 and 15 use the designs tabulated in
SageMath (database.py, MOLS_12_5, MOLS_14_4 and MOLS_15_4), normalized
independently to the identity first row. See SOURCES.md for credits.
"""

from pathlib import Path
import itertools
import json
import sys
from produce import number
from ingredients import root, vec

tables = json.loads((root / "data" / "orthogonal.json").read_text())
orders = (4, 5, 7, 8, 9, 12, 14, 15, 20, 27)


def degree(q):
    return 5 if q in (4, 20) else 6


def row(q, x, y):
    if str(q) in tables:
        return [x, y] + [m[x][y] for m in tables[str(q)]]
    if q == 20:
        return [5 * i + j for i, j in zip(row(4, x // 5, y // 5), row(5, x % 5, y % 5))]
    if q in (4, 8):

        def mul(a, b):
            if b == 0:
                return 0
            return (a if b % 2 else 0) ^ mul((2 * a) ^ (q + 3 if 2 * a >= q else 0), b // 2)

        return [x, y] + [x ^ mul(i, y) for i in range(1, degree(q) - 1)]
    if q in (9, 27):

        def triple(z):
            return (z % 3, z // 3 % 3, z // 9)

        a, b, c = triple(y)
        t = (-b, a, 0) if q == 9 else (-c, a + c, b)

        def add(e, d):
            return sum(3**i * ((j + e * k) % 3) for i, (j, k) in enumerate(zip(triple(x), d)))

        return [x, y] + [add(e, d) for d in (triple(y), t) for e in (1, 2)]
    return [x, y] + [(x + i * y) % q for i in range(1, 5)]


def grid(q):
    return [row(q, x, y) for x in range(q) for y in range(q)]


def prove(q):
    R = grid(q)
    c = degree(q)
    if not all(len(t) == c and min(t) >= 0 and max(t) < q for t in R):
        raise ValueError(f"bad labels for order {q}")
    for i, j in itertools.combinations(range(c), 2):
        if len({(t[i], t[j]) for t in R}) != q * q:
            raise ValueError(f"projection {i,j} failed at order {q}")
    cols = [number(a) for a in zip(*R)] + ["0"] * (6 - c)
    return f"""def cols{q} : Fin 6 → ℕ := {vec(cols)}
def arr{q} := table (q:={q}) (by decide) cols{q}
theorem pass{q} : check {q} {c} {(q*q-1).bit_length()} cols{q} := by decide +kernel
theorem good{q} : Good arr{q} {c} := run (by decide) pass{q}
theorem has{q} : Has {q} {c} := ⟨_,good{q}⟩

"""


def generate(folder):
    folder = Path(folder)
    folder.mkdir(exist_ok=True, parents=True)
    s = """import Frames.Columns

namespace Frames.Embedding.Inputs
open Columns
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 96000000

"""
    s += "".join(map(prove, orders)) + "end Frames.Embedding.Inputs\n"
    (folder / "Arrays.lean").write_text(s)
    print("Arrays", len(orders), len(s))


if __name__ == "__main__":
    generate(sys.argv[1] if len(sys.argv) > 1 else root / "formal" / "Frames")
