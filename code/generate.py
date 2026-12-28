#!/usr/bin/env python3
"""Materialize all 43 generated Lean modules and verify their exact contents."""

import hashlib
import sys
import argparse
from pathlib import Path
import arrays
import ingredients
import produce
import profiles
import spans

root = Path(__file__).resolve().parents[1]


def sha256(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def targets():
    with (root / "formal" / "generated.sha256").open(encoding="ascii") as f:
        return {key: val for val, key in (row.strip().split() for row in f if row.strip())}


def generate(folder):
    folder = Path(folder)
    folder.mkdir(exist_ok=True, parents=True)
    records = targets()
    for name, val in records.items():
        p = folder / name
        if p.exists() and sha256(p) != val:
            raise ValueError(f"file already present with differing contents: {p}")
    for module in (ingredients, arrays, profiles, produce, spans):
        module.generate(folder)
    for name, val in records.items():
        if sha256(folder / name) != val:
            raise ValueError(f"source mismatch: {name}")
    print(f"PASS  {len(records)} generated Lean source hashes", flush=True)


if __name__ == "__main__":
    description = __doc__
    p = argparse.ArgumentParser(description=description)
    p.add_argument("--out", type=Path, default=root / "formal" / "Frames")
    try:
        generate(p.parse_args().out)
    except (OSError, ValueError) as e:
        sys.exit(f"FAIL  {e}")
