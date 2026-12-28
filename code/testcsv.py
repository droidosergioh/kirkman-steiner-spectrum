#!/usr/bin/env python3
"""Exercise the stand-alone CSV reader with correct and altered schedules."""

from pathlib import Path
import tempfile
import sys
import subprocess
from build import build, write_csv


def run(v, u, p, ok):
    cmd = [
        sys.executable,
        "-I",
        "-B",
        "-O",
        str(Path(__file__).with_name("verify_csv.py")),
        str(v),
        str(u),
        str(p),
    ]
    out = subprocess.run(cmd, text=True, capture_output=True)
    if ok:
        if out.returncode != 0 or not out.stdout.startswith("PASS  "):
            raise ValueError(f"{v},{u}: {out.stderr.strip()}")
        print(out.stdout.strip(), flush=True)
    elif out.returncode != 1 or not out.stderr.startswith("FAIL  "):
        raise ValueError("the altered schedule did not trigger a rejection")


def main():
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / "sample.csv"
        for v, u in (
            (3, 1),
            (9, 3),
            (501, 249),
            (645, 321),
            (1077, 537),
            (681, 93),
            (681, 141),
            (27, 7),
        ):
            P = build(v, u)
            write_csv(p, P)
            run(v, u, p, True)
        rows = p.read_text(encoding="ascii").splitlines()

        def mapped(old, new):
            return [rows[0]] + [
                ",".join(
                    [c]
                    + [str(new) if x == str(old) else str(old) if x == str(new) else x for x in t]
                )
                for c, *t in (r.split(",") for r in rows[1:])
            ]

        # Reverse the order of the rows and apply a marking-preserving permutation.
        changed = mapped(1, 6)
        p.write_text("\n".join([changed[0], *reversed(changed[1:])]) + "\n", encoding="ascii")
        run(27, 7, p, True)
        variants = [
            [],
            rows[:-1],
            rows[1:],
            rows + [rows[-1]],
            [rows[0], "0,0,0,0", *rows[2:]],
            [rows[0], "0,0,1,27", *rows[2:]],
            [rows[0], "0,0,1,-1", *rows[2:]],
            [rows[0], "13,1,2,3", *rows[2:]],
            [rows[0], "0,1,2", *rows[2:]],
            [rows[0], "0,0,1,2,3", *rows[2:]],
            [rows[0]] + rows[1:10] + ["1" + r[1:] for r in rows[1:10]] + rows[19:],
            mapped(0, 7),
        ]
        for variant in variants:
            p.write_text("\n".join(variant) + "\n", encoding="ascii")
            run(27, 7, p, False)
        print(f"PASS  exported schedules=8  relabelings=1  corruptions rejected={len(variants)}")


if __name__ == "__main__":
    main()
