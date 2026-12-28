"""Verify the exceptional assignments of marks on five columns."""

from pathlib import Path
import sys
from ranges import root, PATS, proofs
from arrays import row, degree


def keyname(key):
    return "goodMask" + key.replace("-", "_")


def counts(key):
    return [m.bit_count() for m in PATS[key]]


def prove(key):
    q, k, a = map(int, key.split("-"))
    S = PATS[key]
    m = counts(key)
    if not (sum(m) == k and m[-1] == a and len(m) == 5 and 0 <= min(S) <= max(S) < 2**q):
        raise ValueError("mask parameters")
    for i in range(q):
        for j in range(q):
            if sum(x >> t & 1 for x, t in zip(S, row(q, i, j))) == 2:
                raise ValueError("two active cells")
    g = f"good{q}"
    if degree(q) == 6:
        g = f"(fun i j ne _ _ => {g} i j ne i.isLt j.isLt)"
    return f"""theorem {keyname(key)} : Hit {q} {' '.join(map(str,m))} :=
  ⟨arr{q},{','.join(map(str,S))},{g},
   (by decide +kernel),(by decide +kernel),(by decide +kernel),
   (by decide +kernel),(by decide +kernel),(by decide +kernel)⟩

"""


def generate(folder):
    folder = Path(folder)
    folder.mkdir(exist_ok=True, parents=True)
    s = """import Frames.Arrays
import Frames.Pattern

namespace Frames.Embedding.Inputs
open Pattern
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 96000000

"""
    keys = sorted({r[1] for rules in proofs().values() for _, _, r in rules if r[0] == "mark"})
    s += "".join(map(prove, keys)) + "end Frames.Embedding.Inputs\n"
    (folder / "Masks.lean").write_text(s)
    print("Masks", len(keys), len(s))


if __name__ == "__main__":
    generate(sys.argv[1] if len(sys.argv) > 1 else root / "formal" / "Frames")
