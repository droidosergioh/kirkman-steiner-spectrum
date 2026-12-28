# The Steiner subsystem spectrum of Kirkman triple systems

**Sergio Hernandez Lopez** · Preprint 1.0 · 28 December 2026 · [How to cite](CITATION.cff)

[Read the paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean project](formal) · [Independent proof checks](verification/README.md)

[Try the offline schedule checker](reader/Check-theorem.html) · [Print the 27-person schedule](schedule/Schedule-27.pdf) · [Read the symmetry note](symmetry/symmetry.pdf)

The companion [marked frame paper](https://github.com/droidosergioh/marked-kirkman-frames) describes the shared constructions. This repository contains all the arguments and data required for the subsystem result. Download the HTML file to use the reader locally. See the [supplementary checks](symmetry/README.md) and [schedule instructions](schedule/README.md).

## Result and scope

For a positive integer u, **some** Kirkman triple system on v points contains a proper Steiner triple subsystem on u points exactly when

* v is 3 modulo 6,
* u is 1 or 3 modulo 6, and
* v ≥ 2u + 1.

A Kirkman triple system is a schedule of triples. In each round every point occurs once. Every two distinct points occur together exactly once in the entire schedule. The marked set of size u is closed if a triple containing two marked points always contains a third. The one-point subsystem has no triples.

We choose both systems. We make no assertion about embedding a particular prescribed design, about every resolution or about realizing several marked sizes in one system. An inherited resolution on the marked set is a stronger requirement. [Dukes and Lamken](https://arxiv.org/abs/2110.07874) discuss these distinctions and the remaining existence problem. The full theorem incorporates the maximal-subsystem and seven-point conclusions of an earlier working draft. The companion, [*Kirkman frames with a subdesign on half of each group*](https://github.com/droidosergioh/marked-kirkman-frames), gives a uniform frame classification. We attribute the common frame results to that paper and prove the cases needed here independently. Keep the two formal projects in separate folders and use their respective Lean search paths.

## Start with a schedule

Run the following from the repository root. These commands use only Python 3.10+ and its standard library.

```sh
python3 -B code/build.py 27 7 --export small.csv
python3 -I -B -O code/verify_csv.py 27 7 small.csv
python3 -B code/build.py 681 93 --trace --export example.csv
python3 -I -B -O code/verify_csv.py 681 93 example.csv
```

The second example exercises the scaled rule in Section 7.1. Expect 340 rounds, 77,180 triples, 231,540 pairs and 1,426 triples inside the marked set. Each CSV has the header `round,x,y,z`. Rounds and points start at zero. Labels strictly below u are marked. The three point labels in a row form one unordered triple.

`build.py` accepts any admissible pair within available resources and checks the result before writing the file. The optional trace shows each distinct subproblem requested and its rule. The separate `verify_csv.py` uses no code or data from elsewhere in the package. It counts point occurrences and uses a triangular array of pair flags. It accepts permuted CSV rows and checks closure independently. The larger examples use substantial memory since the constructor materializes all triples. In the extended tests the largest example had 5,961 points. To check a pair of very large orders, use the three numerical conditions directly.

## Verify the finite data

```sh
sha256sum -c SHA256SUMS
python3 -B code/reduction.py
python3 -B verify_all.py --python-only
```

The two encodings of the direct inputs are independent of any solver. To check a direct case from just the alternative text records, use `python3 -I -B -O code/expand_seeds.py --case 681 141 --export direct.csv`. The main test expands all 563 schedules, checks each pair again and requires byte-for-byte agreement with the full data. See [SEARCH.md](SEARCH.md) for the format.

The integer reduction uses no design generator. It removes the orders covered by the paper's rules from 308 finite intervals and compares the remaining orders to the direct index. It also checks the masks on 936 grid rows. For the complete numerical replay, use a C++17 compiler named `c++`, Poppler's `pdftotext` and the following command.

```sh
python3 -B verify_all.py --pdf --sources --extended
```

* The two numerical incidence checkers examine 705 input lists containing 4,229,327 triples and 12,687,981 prescribed unordered pairs. Some small inputs represent previously known orders. The counts measure checks. Several designs may have the same parameters.
* The Python checker combines distinctness and the number of allowed pairs. The C++ program separately checks each ordered pair against its prescribed multiplicity. Both reject six deliberately damaged inputs. The CSV tests include twelve more damaged schedules.
* `--pdf` extracts the tables, six splits and the order-27 representatives from the distributed PDF. It checks a four-group starter from `paper/frame4.txt` separately. It repeats the deletion calculation using the numbers on the printed pages. This option is sensitive to text-extraction layout. The direct calculation in `reduction.py` is independent of the PDF renderer.
* `--sources` regenerates the 43 derived Lean modules and checks their digests in a private temporary directory. It also compares seven smaller included modules with the compact basis data. It does not invoke Lean.
* The regular constructor test checks all 114,730 finite allocations, 104 partial fillings, inadmissible inputs and 67 full examples. `--extended` also runs a suite of 993 examples including the 67, every admissible pair with v ≤ 255 and six large instances at u = 931. The two incidence programs check 80,785,842 unordered pairs in that suite.

Reports are under [logs](logs). Individual orders and numerical counts are in [indices](indices). The finite checks and the implementation tests are separate from the universal proof.

The [offline reader](reader/README.md) includes a second constructor and a record of all 114,730 schedules in the finite region. It is optional. The mathematical proof and primary checks in this package are self-contained apart from software dependencies.

## Replay the mathematical proof

Read `Review.orderSpectrum` in [Unordered.lean](formal/Frames/Unordered.lean) for the numerical statement using ordinary sets of triples. The equivalent `Review.labelledSpectrum` allows a given nonempty subset of a finite labelled point set, while still choosing the triples on it.

The package pins Lean 4.37.0 and mathlib revision `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. Use an installation of Lean and Lake that honors `formal/lean-toolchain`. Obtaining the dependencies the first time requires a network connection and space for mathlib. Once cached, reruns can work offline.

```sh
cd formal
lake exe cache get
lake --no-cache env python3 -B recheck.py --nanoda --fresh
```

Omit the cache download when the matching dependencies are present. The flags can be omitted individually. Without them the script still regenerates the certificates, compiles all 128 modules in import order and checks all 28 axiom reports. Compilation uses one thread, errors on warnings and a fresh temporary build directory. Several GB of working memory and roughly 250 MB of temporary storage were sufficient, in addition to the toolchain and dependencies. Runtime and resource use vary.

* `--nanoda` streams the theorems listed in [Proofs.lean](formal/Proofs.lean) and their dependencies through `leanexport` to `nanoda_bin`, the external Rust type checker. Both binaries must be on PATH. The clean build checked 18,454 declarations. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
* `--fresh` uses `leanchecker --fresh -v Frames` to replay all imports in an empty Lean kernel environment.
* The mathematical proof assumes no solver output, no unproved design existence result and no execution of compiled certificate code as an axiom. Incidence computations are checked by kernel reduction. Check the precise mathematical scope against [Design.lean](formal/Frames/Design.lean).
* The separately included [Work.lean](extras/Work.lean) checks the abstract cost recurrence under the child-size and local cost assumptions in Section 10. Run `lake --no-cache env python3 -B ../extras/work_check.py --nanoda --fresh` from `formal`. The classification is independent of this extra check. The implementation and the machine model have no formal cost semantics in this package.

The distribution contains 85 Lean modules in the main project plus the generator and the digests of the 43 larger generated modules. To inspect these in place, run `python3 -B code/generate.py` from the package root. The normal recheck does this in temporary storage. A manual Lake build requires this generation step before `lake build Frames`. The supplied clean replay needs no pre-existing local proof objects.

## Where to look

[PROOF-GUIDE.md](PROOF-GUIDE.md) maps the mathematical argument to the Lean files and explains how to inspect a single case. [SEARCH.md](SEARCH.md) describes how the finite witnesses were found. [SOURCES.md](SOURCES.md) records the source of the three exceptional square arrays, mathematical references and software.

Regenerate the numerical tables with `python3 -B code/print_data.py --write`. To compare without writing, omit `--write`. The manuscript uses TeX Live with Palatino, amsmath, microtype, fancyvrb, TikZ and hyperref. From `paper` run `pdflatex -no-shell-escape -halt-on-error main.tex` three times. The repository includes the PDF.

## Reproduce the paper

From the repository root, use a fresh output directory and pdfLaTeX with the TeX Live packages listed in [the source](paper/main.tex).

```sh
mkdir typeset
cd paper
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=../typeset main.tex || exit 1
done
```

[Check the file hashes](SHA256SUMS) from the repository root with `sha256sum -c --quiet SHA256SUMS`. The [proof export guide](verification/README.md) explains how to replay the proof terms without a full source build.

## Disclosure

This paper was made with AI. The manuscript is a preprint. The computational checks are documented so that readers can evaluate the claims independently.

## Licenses

See [CC BY 4.0 for the manuscript](LICENSE-PAPER), [MIT for original software](LICENSE) and [third-party notices](THIRD-PARTY-NOTICES.md).
