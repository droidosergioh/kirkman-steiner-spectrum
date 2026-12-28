# Checking the proof terms

[Manuscript](../paper/main.pdf) · [Lean sources](../formal) · [Checked declarations](main/roots.txt) · [Statements as read by Nanoda](reports/main/nanoda_bin-main.txt)

- **Subsystems.** `Review.orderSpectrum` is the equivalence for a proper closed set in some resolution. `Review.labelledSpectrum` allows a prescribed set of labels. It does not prescribe the internal blocks. `Frames.subsystemSpectrum` is the underlying construction theorem. The abstract work recurrence is separately checked in the source package.

The [clean source build](logs/build-main.txt) covered 128 project modules and 28 selected axiom reports. The exported terms include 18,454 named declarations, counting dependencies. The allowed axioms are `propext`, `Quot.sound` and `Classical.choice`. The definitions and quantifiers determining the mathematical interpretation deserve separate review.

## Replay

Run the following from this directory. The inventory reads the compressed file with standard-library Python 3.10+ and checks its digest, format, names and axioms. The subsequent commands require [separately installed checkers](NOTICES.md) on PATH. Use a fresh directory for temporary files, with space for the uncompressed export and several GB of available memory.

```sh
python3 -IBO check.py main --inventory-only
python3 -IBO check.py main --checker nanoda_bin --control
python3 -IBO check.py main --checker con-leche --control
```

The control changes the type of `Review.orderSpectrum` to `False` in a temporary copy. Success requires acceptance of the original stream followed by rejection of the altered one. A Rust panic in the negative-control report records the deliberate mismatch. Both con-leche and con-ron use verified mode with one worker.

[Nanoda](logs/main.txt) and [con-leche](logs/main-leche.txt) accepted the proof terms and rejected the altered control. An optional con-ron run for this project stopped at its memory limit without a verdict. The [raw reports](reports/main) contain the checker outputs. Use `--checker con-ron` to run the optional third checker separately.

## Regenerate

After setting up the pinned Lean dependencies as described in the [main guide](../README.md), run these commands from this directory. The first builds the proof sources in temporary storage and needs Lean 4.37.0, leanexport and leanchecker. Choose an unused destination.

```sh
(cd ../formal && lake env python3 -B ../verification/src/regenerate.py main ../verification/rebuilt.ndjson.xz --fresh)
python3 -IBO check.py main --reexport rebuilt.ndjson.xz --control
```

The script compares the uncompressed bytes with the distributed export and runs a separate proof checker. Investigate serialization differences before claiming that two exports are byte-identical.
