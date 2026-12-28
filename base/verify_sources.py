#!/usr/bin/env python3
"""Check all seven included small Lean certificate modules against their compact data."""

from pathlib import Path
import pack_bases, pack_fano, pack_one
import fano

ROOT = Path(__file__).resolve().parent


def main():
    files = {"Basis": pack_bases.bases(), "OneBasis": pack_one.bases(), **pack_fano.all_sources()}
    for name, s in files.items():
        p = ROOT.parent / "formal" / "Frames" / (name + ".lean")
        if p.read_bytes() != s.encode("utf-8"):
            raise ValueError("basis mismatch " + name)
    if fano.fano_seeds() != (ROOT / "certificates" / "fano" / "orbits.txt").read_text(
        encoding="ascii"
    ):
        raise ValueError("Fano orbits")
    print(f"PASS  {len(files)} included Lean modules and Fano orbit representatives")


if __name__ == "__main__":
    main()
