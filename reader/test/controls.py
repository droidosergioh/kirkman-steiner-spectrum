#!/usr/bin/env python3
"""Exercise the independent checker on intact and damaged copies of k = 1."""

from pathlib import Path
import array
import os
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def need(ok, what):
    if not ok:
        raise ValueError(what)


def main():
    need(
        sys.byteorder == "little" and array.array("H").itemsize == 2,
        "need little-endian uint16",
    )
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "check"
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++20",
                "-O3",
                "-Wall",
                "-Wextra",
                "-Wpedantic",
                "-Werror",
                "test/replay.cpp",
                "-lcrypto",
                "-o",
                str(exe),
            ],
            cwd=ROOT,
            check=True,
        )
        data = subprocess.check_output(["node", "test/feed.js", "1", "1"], cwd=ROOT)

        def check(b, error=None):
            p = subprocess.run([exe, "1", "1"], cwd=ROOT, input=b, capture_output=True)
            if error is None:
                need(
                    p.returncode == 0 and b"schedules 133, pairs 3927435" in p.stdout,
                    "valid control failed",
                )
            else:
                need(
                    p.returncode == 1 and error.encode() in p.stderr,
                    "unexpected result for " + error,
                )
            print("PASS ", error or "133 intact schedules")

        check(data)
        # The first instance has v=15 and u=7. Change its first round only.
        words = array.array("H", data[:60])

        def patch(f, error):
            c = words[:]
            f(c)
            check(c.tobytes() + data[60:], error)

        patch(lambda c: c.__setitem__(0, 15), "label outside the order")
        patch(lambda c: c.__setitem__(0, c[1]), "person repeated in a round")
        patch(
            lambda c: c.__setitem__(
                slice(0, 15),
                array.array(
                    "H", [0, 1, 7] + [a for a in range(15) if a not in (0, 1, 7)]
                ),
            ),
            "marked subset is not closed",
        )
        patch(
            lambda c: c.__setitem__(slice(15, 30), c[:15]),
            "missing or unexpected partner",
        )

        def swap(c):
            # A different valid order of the first triple only changes the digest.
            c[0], c[1] = c[1], c[0]

        patch(swap, "schedule digest disagrees with ledger")
        check(data[:-1], "truncated input stream")
        check(data + b"\0", "extra input data")
        print("PASS  seven distinct failure modes detected")


if __name__ == "__main__":
    main()
