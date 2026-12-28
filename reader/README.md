# Checking the Kirkman subsystem spectrum

Companion to *The Steiner subsystem spectrum of Kirkman triple systems* • 28 December 2026

[Open the offline reader](Check-theorem.html) · [Ledger summary](logs/ledger.txt) · [Independent replay](logs/cpp-full.txt) · [Browser tests](logs/browser.txt)

## One schedule

Save `Check-theorem.html` and open it in a current desktop browser. It contains the numerical inputs and all the code needed for the display. Start with 27 people, seven of them marked. The 13 rounds each partition all 27 people into nine triples. The reader checks all 351 pairs, including the 21 pairs of marked people. Whenever two marked people meet, their third partner must also be marked. A marked person may otherwise meet two unmarked people.

The numeric decision accepts positive decimal orders up to 256 digits. Constructing, inspecting, importing and exporting a full resolution in the browser is limited to 6,003 people. The labelled CSV places the marked points first, numbered 0 through u−1. Rounds, participants and the search display use zero-based labels. When importing a CSV, the numerical inputs must describe the file. The inspector tests all rounds and pairs, including the closure of the marked subset.

The criterion is v ≡ 3 modulo 6, u ≡ 1 or 3 modulo 6, and v ≥ 2u+1. It asks for some resolution with that many marked people. It cannot certify a prescribed set of triples in advance. The general theorem is `Review.orderSpectrum` in the [Lean proof](../formal/Frames/Unordered.lean). Arithmetic in the reader, the constructive JavaScript program and the tests below are independent ways to inspect examples.

## Finite region

The ledger covers k = 1 through 154. For each k, take u = 6k+1 and u = 6k+3. Use all v congruent to 3 modulo 6 between 2u+1 and 36k+375 inclusive. These are the 308 windows in the paper. Values of u above this region and the extension to unbounded v use the proven construction rules. The reader also implements the small orders u = 1 and 3.

| Quantity | Count |
|---|---:|
| Parameter pairs and schedules | 114,730 |
| Rounds | 146,786,332 |
| Triples | 155,456,378,000 |
| Unordered pair occurrences | 466,369,134,000 |
| Marked pair occurrences | 23,379,941,739 |
| Cases also constructed in Python and compared label by label via their digests | 1,286 |

The 993 examples in `test/expected.csv` include 894 in this region. Another 891 finite examples in `test/witness.csv` overlap the first set. The union inside the region contains 1,286 distinct parameter pairs. Hash comparisons test that two serializations agree. The actual incidence checks visit the people and verify their partners, independently of any digest.

`results/orders.csv` has one row per (v,u). It records the top construction rule, counts, the number of distinct subproblems and a SHA-256 digest. The digest covers labels as unsigned 16-bit integers in little-endian order, traversing round, triple and position in that order. `results/inputs.sha256` holds the digests of `tool/engine.js` and `bank.json`, in that order. The listed rule and subproblem counts are checked against the separate Python plan. Fresh runs use the same fixed schedules.

## Short checks

Run commands in this directory using Python 3.10+ and Node.js 18+ on a little-endian host.

```sh
sha256sum -c SHA256SUMS
python3 -IBO test/ledger.py
python3 -IB make.py another.html
cmp Check-theorem.html another.html
cat tool/engine.js test/decode.js | node
cat tool/engine.js tool/service.js test/import.js | node
cat tool/engine.js test/compare.js | node
node test/pick.js
node test/pick.js --windows
node test/pick.js 681 93
```

The ledger check reads all rows, compares the samples and checks the recurrence records. It does not expand all 114,730 schedules. The decode check expands 705 input records. The import test exercises eight round trips and rejects 19 damaged inputs. The default `pick.js` set includes every direct case and all 18 rule types. The window option tests one schedule from each window. See the [browser log](logs/browser.txt) for the UI tests. To rerun them use `python3 -B test/browser.py` with Playwright for Python and Chromium installed. Set `CHROMIUM_PATH` if needed.

## Independent C++ replay

Use C++20 with the OpenSSL headers and library for the digest comparison. The first command builds a temporary checker, tests all 133 schedules for k = 1 and exercises seven failure modes. Swapping the first two labels of a triple keeps the design valid but changes its exact serialization. The other mutations test structural checks and framing.

```sh
python3 -IBO test/controls.py
c++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror test/replay.cpp -lcrypto -o replay
node test/feed.js 1 1 | ./replay 1 1
```

For the full check, use a shell with pipeline error reporting and run

```sh
set -o pipefail
node test/feed.js | ./replay
```

The input format is just the label stream. The C++ checker enumerates the admissible orders itself, independently checks all partner lists, round partitions and closure, and checks each digest against the ledger. Since the total number of partner occurrences is exactly v(v−1) in a resolution, full coverage of the v−1 other people for each participant proves uniqueness too. The full stream is 932,738,268,000 bytes. It is processed one schedule at a time without storing that volume on disk. Allow several hours. For a smaller range supply the same first and last k to both commands.

## Full JavaScript reconstruction

```sh
node test/full.js
python3 -IBO test/ledger.py --dir test/full --merge fresh-orders.csv
cmp fresh-orders.csv results/orders.csv
```

Windows are resumable. To start over choose a new directory in `OUT` and use the same path for `--dir`. For three processes run `node test/full.js 0 3`, `node test/full.js 1 3` and `node test/full.js 2 3` with the same output directory. Wait for all three before merging. Each process constructs its assigned schedules and runs the JavaScript checker. The supplied ledger was merged from this run.

## Recover the inputs from the main project

Run these commands from the reader directory, with the full project in the parent directory. Use new file names and compare the results with the supplied inputs.

```sh
python3 -IB make_data.py .. newbank.json
cmp newbank.json bank.json
python3 -IBO test/plan.py .. newwindows.csv
cmp newwindows.csv test/windows.csv
python3 -IBO test/python_output.py .. newexpected.csv
cmp newexpected.csv test/expected.csv
python3 -IBO test/witness.py .. newwitness.csv
cmp newwitness.csv test/witness.csv
```

The two Python construction runs are slower than checking the stored samples. The original arrays, their [credits](../SOURCES.md), the [proof guide](../PROOF-GUIDE.md) and a separate [schedule checker](../code/verify_csv.py) are in the main project.
