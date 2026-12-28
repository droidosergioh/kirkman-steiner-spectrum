"""Create Lean proofs for grouped frames and partially filled schedules."""

from pathlib import Path
import sys
import json
from produce import number

root = Path(__file__).resolve().parents[1]


def read(name):
    return json.loads((root / "data" / f"{name}.json").read_text())


panels = read("panels")
holes = read("holes")


def vec(l):
    return "![" + ",".join(map(str, l)) + "]"


top = """import Frames.CertPanel
import Frames.CertPiece
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

namespace Frames.Embedding.Inputs
open Packed Serial

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 96000000

"""
end = "end Frames.Embedding.Inputs\n"


def certify(key, v, r, k, p, e, b, rows):
    cols = list(zip(*[(j, *t) for j, R in enumerate(rows) for t in R]))
    n = len(cols[0])
    body = ",\n    ".join(number(c) for c in cols)
    i, j = (r * v - 1).bit_length(), (v * v - 1).bit_length()
    return f"""def d_{key} : Table.Data :=
  ⟨{body}⟩

theorem ok_{key} : testData {n} {v} {r} {k} d_{key} {p} {e} {b} := by decide +kernel
theorem par_{key} : sort {i} (levels {n} {v} d_{key} {p}) = descending ({r}*{v}) := by decide +kernel
theorem ed_{key} : sort {j} (links {n} {v} {k} d_{key} {e}) = descending ({v}*{v}) := by decide +kernel

"""


def panel(key):
    w, a, p = panels[key]
    m = sum(w)
    l = len(w)
    n = sum(map(len, p))
    o = [sum(w[:i]) for i in range(l)]
    W, A, O = vec(w), vec(a), vec(o)
    if key.startswith("core"):
        W = f"(fun _ : Fin {l} => 2)"
        A = f"(fun _ : Fin {l} => 6)"
        O = f"(fun i : Fin {l} => 2*i.val)"
    code = certify(
        key, 6 * m, 3 * m, 0, f"(boxes 3 {O} {W})", f"(boxes 6 {O} {W})", f"(bands {O} {A})", p
    )
    return code + f"""theorem {key} : Ready {W} {A} :=
  certify (o:={O}) (m:={m}) (n:={n})
    (by constructor <;> decide +kernel) (by decide +kernel) (by decide +kernel)
    (verifyData ok_{key} par_{key} ed_{key})

"""


def hole(key):
    s, a, c, t, p = holes[key]
    code = certify(
        key,
        6 * s + c,
        3 * s + c // 2,
        6 * s,
        f"(holeRounds {s} {c})",
        f"(holePairs {s} {c})",
        f"(holeMarks {s} {a} {t})",
        p,
    )
    return code + f"""theorem {key} : Piece {s} {a} {c} {t} 0 :=
  certifyPiece (n:={sum(map(len,p))}) (verifyData ok_{key} par_{key} ed_{key})
    (by decide) (by decide) (by decide)

"""


def generate(folder):
    folder = Path(folder)
    folder.mkdir(exist_ok=True, parents=True)
    for name, fn, items in [
        ("Rows", panel, [k for k in panels if not k.startswith("core")]),
        ("Cores", panel, [k for k in panels if k.startswith("core")]),
        ("Holes", hole, list(holes)),
    ]:
        src = top + "".join(map(fn, items)) + end
        (folder / f"{name}.lean").write_text(src)
        print(name, len(items), len(src), flush=True)


if __name__ == "__main__":
    generate(sys.argv[1] if len(sys.argv) > 1 else root / "formal" / "Frames")
