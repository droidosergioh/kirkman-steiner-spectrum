"""Convert the finite interval cover to Lean proofs with explicit endpoints."""

from pathlib import Path
import sys
from ranges import root, BOUND, proofs
from profiles import keyname, counts
from arrays import degree, orders
from produce import groups


def grid(q, cols):
    if q in orders:
        if degree(q) < cols:
            raise ValueError("too few columns")
        v = f"has{q}"
    else:
        if q % 6 not in (1, 5):
            raise ValueError("missing array")
        v = f"(Has.basic (q:={q}) (by decide) (by decide))"
    return v + (".left" if cols == 5 and degree(q) == 6 else "")


def single(k, d, l, h, r):
    cmd = r[0]
    if cmd == "max":
        return f"boundary {k} (by decide)"
    if cmd == "fano":
        return f"fano {h}"
    if cmd == "direct":
        return f"direct (k:={k}) (δ:={d}) (m:={l}) case_d{6*l+3}_{6*k+1+2*d}"
    if cmd == "trip":
        return f"triple (n:={r[1]}) (by decide)"
    if cmd == "mark":
        key, w = r[1:]
        b = w * (4 * int(key.split("-")[0]) + counts(key)[4])
        return f"mask {w} {l-b} {h-b} {keyname(key)} (by decide)"
    q = r[1]
    G = grid(q, 6 if cmd in ("six", "end", "inter") else 5)
    T = cmd
    n = 3
    if cmd == "four5":
        T += f" (j:={r[2]})"
    if cmd == "inter":
        T += f" (j:={r[2]}) (i:={r[3]})"
        n = 4
    if cmd in ("end", "tail"):
        T = "endRange" if cmd == "end" else "tail"
        n = 2
    if cmd in ("four6", "tri6"):
        T += f" {r[2]} {r[3]}"
        G += f" core{q}"
        n = 6 + (cmd == "tri6")
    return T + f" (by decide) {G}" + " (by decide)" * n


def merge(name, t, start=0):
    if len(t) == 1:
        return t[0]
    l = len(t) // 2
    return (
        f"({name}\n"
        + " " * (start + 2)
        + merge(name, t[:l], start + 2)
        + "\n"
        + " " * (start + 2)
        + merge(name, t[l:], start + 2)
        + " (by decide))"
    )


def block(k, d, spans):
    L = [f"theorem spans{d}_{k} : Window {d} {k} {k} := by"]
    terms = []
    for p, (l, h, r) in enumerate(spans):
        L.append(f"  have p{p} : Span {k} {d} {l} {h} := {single(k,d,l,h,r)}")
        terms.append(f"p{p}")
    L.append(
        "  exact Window.point (trim\n    " + merge("link", terms, 4) + " (by decide) (by decide))"
    )
    return "\n".join(L) + "\n\n"


def header(deps):
    return "".join(f"import Frames.{t}\n" for t in deps) + """
namespace Frames.Embedding.Cover
open Inputs Bank Span

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

"""


end = "end Frames.Embedding.Cover\n"


def generate(folder):
    folder = Path(folder)
    folder.mkdir(exist_ok=True, parents=True)
    bypair = {(v, u): f"Systems{i:02}" for i, b in enumerate(groups(), 1) for v, u, _ in b}
    bank = proofs()
    deps = ["Windows", "Systems01"]
    outcome = []
    for d in range(2):
        stop = 1
        windows = []
        while stop < BOUND:
            start = stop
            n = 0
            pieces = []
            modules = set(deps)
            while n < 320 and stop < BOUND:
                k = stop
                T = bank[k, d]
                n += len(T)
                pieces.append(block(k, d, T))
                for l, h, r in T:
                    if r[0] == "direct":
                        modules.add(bypair[6 * l + 3, 6 * k + 1 + 2 * d])
                stop += 1
            module = f"Window{d}{len(windows):02}"
            name = f"part{d}_{start}"
            s = header(sorted(modules)) + "".join(pieces)
            s += f"theorem {name} : Window {d} {start} {stop-1} :=\n  "
            s += (
                merge("Window.join", [f"spans{d}_{k}" for k in range(start, stop)], 2)
                + "\n\n"
                + end
            )
            (folder / f"{module}.lean").write_text(s)
            print(module, n, len(s), flush=True)
            windows.append((module, name))
        outcome.append(windows)
    s = header([module for w in outcome for module, name in w])
    for d, w in enumerate(outcome):
        s += f"theorem cover{d} : Window {d} 1 {BOUND-1} :=\n  "
        s += merge("Window.join", [name for module, name in w], 2) + "\n\n"
    (folder / "Cover.lean").write_text(s + end)
    print("Cover", flush=True)


if __name__ == "__main__":
    generate(sys.argv[1] if len(sys.argv) > 1 else root / "formal" / "Frames")
