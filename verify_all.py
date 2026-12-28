#!/usr/bin/env python3
"""Verify the finite inputs and constructor. No Lean installation is needed here.

Run "python3 -B verify_all.py --pdf --sources" in the extracted directory.
Use --python-only on machines without a C++ compiler. See formal/recheck.py
for a clean proof replay of the full equivalence.
"""

import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def files():
    manifest = ROOT / "SHA256SUMS"
    if not manifest.exists():
        print("Integrity list absent in working tree. Skipping SHA256SUMS.", flush=True)
        return
    entries = set()
    for line in manifest.read_text(encoding="ascii").splitlines():
        dig, s = line.split("  ", 1)
        p = ROOT / s
        if s in entries or not p.resolve().is_relative_to(ROOT) or not p.is_file():
            raise ValueError(f"invalid manifest entry {s}")
        if hashlib.sha256(p.read_bytes()).hexdigest() != dig:
            raise ValueError(f"checksum mismatch for {s}")
        entries.add(s)
    if (
        not {
            "formal/Frames/Embedding.lean",
            "formal/Frames/Design.lean",
            "data/systems.xz",
            "paper/main.pdf",
            "code/build.py",
            "code/reduction.py",
        }
        <= entries
    ):
        raise ValueError("incomplete manifest")
    print(f"PASS  {len(entries)} file checksums", flush=True)


def run(script, *args, record=None):
    folder = "base" if script == "verify_sources" else "code"
    cmd = [sys.executable, "-B", "-O", folder + "/" + script + ".py", *args]
    print("\n" + script + ".py", flush=True)
    raw = subprocess.check_output(cmd, cwd=ROOT)
    print(raw.decode("utf-8").strip(), flush=True)
    if record:
        actual = raw.decode("utf-8").splitlines()
        saved = (ROOT / "logs" / (record + ".txt")).read_text(encoding="utf-8").splitlines()
        if actual != saved:
            raise ValueError("report differs from " + record + ".txt")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--python-only", action="store_true", help="omit the independent C++17 checker"
    )
    parser.add_argument(
        "--extended", action="store_true", help="also construct all examples in extended.csv"
    )
    parser.add_argument(
        "--sources",
        action="store_true",
        help="regenerate 43 Lean modules and check their digests",
    )
    parser.add_argument(
        "--pdf", action="store_true", help="audit the printed tables with pdftotext"
    )
    opt = parser.parse_args()
    files()
    run("print_data")
    run("expand_seeds", "--compare", "data/systems.xz", record="seeds")
    run("reduction", record="reduction")
    if opt.pdf:
        run("paper_check", record="printed")
    for script, rec in (
        ("basecheck", "bases"),
        ("finite", "finite"),
        ("testbuild", "construction"),
    ):
        if opt.python_only:
            run(script, "--python-only")
        else:
            run(script, record=rec)
    run("testcsv", record="csv")
    if opt.sources:
        run("verify_sources", record="basissources")
        with tempfile.TemporaryDirectory() as work:
            run("generate", "--out", work)
    if opt.extended:
        if opt.python_only:
            run("testbuild", "--extended", "--python-only")
        else:
            run("testbuild", "--extended", record="extended")
    print("\nPASS  all requested finite and construction checks", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(f"FAIL  {exc}")
