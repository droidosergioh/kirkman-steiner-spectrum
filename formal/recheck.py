#!/usr/bin/env python3
"""Clean build with Lean and the dependencies in LEAN_PATH.

Use 'lake --no-cache env python3 -B recheck.py --nanoda --fresh' from the formal folder.
A new private build directory is used and removed on exit.
"""

from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PROJECT = "Frames"
VERSION = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def need(ok, what):
    if not ok:
        raise ValueError(what)


def proof_sources(srcroot):
    sys.path.insert(0, str(ROOT.parent / "code"))
    import generate

    srcroot.mkdir()
    folder = srcroot / PROJECT
    folder.mkdir()
    derived = generate.targets()
    for path in (ROOT / PROJECT).glob("*.lean"):
        if path.name in derived:
            need(
                generate.sha256(path) == derived[path.name],
                "modified certificate module " + path.name,
            )
        else:
            shutil.copyfile(path, folder / path.name)
    shutil.copyfile(ROOT / "Frames.lean", srcroot / "Frames.lean")
    generate.generate(folder)
    out = {PROJECT: srcroot / "Frames.lean"}
    for f in folder.glob("*.lean"):
        out[PROJECT + "." + f.stem] = f
    return out


def order(paths):
    active = set()
    seen = set()
    listing = []

    def visit(name):
        need(name not in active, "import cycle")
        if name in seen:
            return
        need(name in paths, f"missing module {name}")
        active.add(name)
        src = paths[name].read_text(encoding="utf-8")
        for dep in re.findall(r"^import\s+(\S+)", src, re.M):
            if dep == PROJECT or dep.startswith(PROJECT + "."):
                visit(dep)
            else:
                need(dep.startswith("Mathlib."), "unknown dependency " + dep)
        active.remove(name)
        seen.add(name)
        listing.append(name)

    visit(PROJECT)
    need(seen == set(paths), "unreachable proof source " + str(set(paths) - seen))
    return listing


def audit(env):
    names = re.findall(r"^#print axioms (\S+)", (ROOT / "Proofs.lean").read_text(), re.M)
    need(
        len(names) == len(set(names))
        and {
            "Frames.subsystemSpectrum",
            "Review.formulations",
            "Review.setSpectrum",
            "Review.labelledSpectrum",
            "Review.orderSpectrum",
            "Frames.subsystemNecessary",
            "Frames.subsystemSufficient",
            "Frames.Embedding.all",
            "Frames.Embedding.Cover.cover0",
            "Frames.Embedding.Cover.cover1",
        }
        <= set(names),
        "missing or duplicated declarations",
    )
    text = subprocess.check_output(
        ["lean", "-DautoImplicit=false", "Proofs.lean"], text=True, env=env, cwd=ROOT
    )
    print(text, end="", flush=True)
    records = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text)
    need(sorted(n for n, _ in records) == sorted(names), "incomplete axiom report")
    for n, body in records:
        need(set(w.strip() for w in body.split(",")) <= STANDARD, "unexpected axiom in " + n)
    return names


def nanoda(env, names):
    print("Checking exported declarations with Nanoda", flush=True)
    print(
        subprocess.check_output(["nanoda_bin", "--help"], env=env, text=True)
        .strip()
        .splitlines()[0],
        flush=True,
    )
    with subprocess.Popen(
        ["leanexport", PROJECT, "--", *names], env=env, cwd=ROOT, stdout=subprocess.PIPE
    ) as producer:
        try:
            result = subprocess.run(
                ["nanoda_bin", "nanoda.json"],
                env=env,
                cwd=ROOT,
                stdin=producer.stdout,
                stdout=subprocess.PIPE,
                text=True,
            )
        finally:
            producer.stdout.close()
        producer.wait()
        print(result.stdout, flush=True)
        need(result.returncode == producer.returncode == 0, "external type check failed")
        need(
            re.search(r"Checked [1-9]\d* declarations with no errors", result.stdout),
            "no external success record",
        )
        need(
            all(
                "theorem " + n + " " in result.stdout
                for n in (
                    "Frames.subsystemSpectrum",
                    "Review.formulations",
                    "Review.setSpectrum",
                    "Review.labelledSpectrum",
                    "Review.orderSpectrum",
                    "Frames.subsystemNecessary",
                    "Frames.subsystemSufficient",
                    "Frames.Embedding.all",
                    "Frames.maximumAll",
                    "Frames.fanoSpectrum",
                )
            ),
            "missing central theorem in external report",
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nanoda", action="store_true", help="use independent type checker")
    parser.add_argument("--fresh", action="store_true", help="also replay imports from scratch")
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version, flush=True)
    need("version " + VERSION + "," in version, "select the pinned Lean toolchain")
    if args.nanoda:
        need(
            shutil.which("nanoda_bin") and shutil.which("leanexport"),
            "need both nanoda_bin and leanexport",
        )
    env = os.environ.copy()
    deps = []
    for name in env.get("LEAN_PATH", "").split(os.pathsep):
        if not name:
            continue
        path = Path(name).resolve()
        if path == (ROOT / ".lake/build/lib/lean").resolve() or (path / PROJECT).exists():
            continue
        deps.append(str(path))
    need(
        any((Path(p) / "Mathlib/Data/ZMod/Basic.olean").is_file() for p in deps),
        "prebuilt mathlib is missing from LEAN_PATH. See the README.",
    )
    with tempfile.TemporaryDirectory(prefix="embedding-check-") as work:
        srcroot = Path(work) / "src"
        paths = proof_sources(srcroot)
        listing = order(paths)
        dest = Path(work) / "objects"
        (dest / PROJECT).mkdir(parents=True)
        env["LEAN_PATH"] = os.pathsep.join([str(dest), *deps])
        env["LEAN_NUM_THREADS"] = "1"
        for i, name in enumerate(listing, 1):
            src = paths[name].relative_to(srcroot)
            target = dest / src.with_suffix(".olean")
            print(f"{i:02}/{len(listing)}  {name}", flush=True)
            subprocess.run(
                [
                    "lean",
                    "-DElab.async=false",
                    "-j1",
                    "-s",
                    "262144",
                    "-DautoImplicit=false",
                    "-DwarningAsError=true",
                    "-o",
                    str(target),
                    str(src),
                ],
                env=env,
                cwd=srcroot,
                check=True,
            )
            need(target.is_file(), f"missing {name} artifact")
        names = audit(env)
        if args.nanoda:
            nanoda(env, names)
        if args.fresh:
            print("Replaying all imports in an empty Lean kernel environment", flush=True)
            subprocess.run(
                ["leanchecker", "--fresh", "-v", PROJECT], cwd=ROOT, env=env, check=True
            )
        print(f"PASS  {len(listing)} modules and {len(names)} axiom reports", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as err:
        sys.exit(f"FAIL {err}")
