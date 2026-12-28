#!/usr/bin/env python3
"""Check the cost recurrence independently of the incidence construction.
Run from formal using lake env python3 -B ../extras/work_check.py.
"""

import argparse, json, os, subprocess, tempfile
from pathlib import Path

src = Path(__file__).resolve().parent
proof = "ResolutionWork.quadratic"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nanoda", action="store_true")
    parser.add_argument("--fresh", action="store_true")
    opt = parser.parse_args()
    with tempfile.TemporaryDirectory() as dest:
        env = os.environ.copy()
        env["LEAN_PATH"] = dest + os.pathsep + env["LEAN_PATH"]
        env["LEAN_NUM_THREADS"] = "1"

        def run(*cmd, **opts):
            return subprocess.run(cmd, env=env, cwd=src, check=True, **opts)

        run(
            "lean",
            "-j1",
            "-DwarningAsError=true",
            "-DElab.async=false",
            "-DautoImplicit=false",
            "-o",
            str(Path(dest) / "Work.olean"),
            "Work.lean",
        )
        if opt.nanoda:
            config = json.loads((src.parent / "formal" / "nanoda.json").read_text())
            config["pp_declars"] = [proof]
            p = Path(dest) / "nanoda.json"
            p.write_text(json.dumps(config))
            with subprocess.Popen(
                ["leanexport", "Work", "--", proof], cwd=src, stdout=subprocess.PIPE, env=env
            ) as pr:
                try:
                    run("nanoda_bin", str(p), stdin=pr.stdout)
                finally:
                    pr.stdout.close()
                if pr.wait() != 0:
                    raise ValueError("export failed")
        if opt.fresh:
            run("leanchecker", "--fresh", "-v", "Work")
        print("PASS  abstract work recurrence")


if __name__ == "__main__":
    main()
