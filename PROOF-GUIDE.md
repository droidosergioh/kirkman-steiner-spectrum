# Guide to the proof and data

## First audit the statement

Read [Unordered.lean](formal/Frames/Unordered.lean) for the set-theoretic statement. The last theorem, `Review.orderSpectrum`, quantifies over resolutions and subsets of the indicated size. Properness is inside the existential. The theorem `Review.labelledSpectrum` fixes the marked subset and allows any finite point type. An empty set of inner triples is valid for one marked point. The proof derives the number of rounds and triples from the axioms.

[Design.lean](formal/Frames/Design.lean) and [Embedding.lean](formal/Frames/Embedding.lean) give the equivalent indexed statement. The following modules use the namespace `Frames`, with the weighted construction in `Frames.Embedding`.

A schedule has a point type V, a round type R, b blocks in every round and a function `R → Fin b → Fin 3 → V`. A mark predicate S picks out the subsystem. The field `parallel` makes the positions in a fixed round biject onto V. In particular every triple contains three different points. The field `pairs` gives a unique round and block for each pair of distinct points. The field `closed` requires a third mark whenever there are two. Hence the triples wholly in S cover every pair of its members exactly once. The field `proper` rules out taking the entire system.

`ExistsKTS v u` quantifies existentially over all this data. `subsystemSpectrum` assumes only `0 < u`. Its conclusion permits precisely the three arithmetic conditions of Theorem 1. The proof of necessity counts the pairs inside the marked subset, uses parity and counts the partners of an outside point. No asymptotic cutoff or design input occurs as a hypothesis.

## Follow one case through the proof

Take v = 681 and u = 93. Write v = 6m+3 and u = 6k+1+2δ. Thus m = 113, k = 15, δ = 1. The [interval index](indices/intervals.csv) has the line

```csv
15,1,93,113,113,113,113,tri6,4,5,2
```

The last four entries mean T6 with q = 4, y = 5, h = 2. The parameter check is 24·4 + 3·5 + 2 = 113. After inflation the five private groups have weights 24, 24, 24, 24 and 15. With the common set of fifteen points this gives 6·111 + 15 = 681. The private numbers of marks are 24, 24, 24, 18 and 0, with three more in the common set. The fourth group uses the full schedule on 159 points with 21 marks. That schedule is one of the checked direct inputs. Its copy of the fifteen common points has no imposed resolution. The other four fillings omit all pairs internal to those points.

For that construction, run `python3 -B code/build.py 681 93 --trace`. In the formal proof, follow `Span.tri6` in [High.lean](formal/Frames/High.lean), then the supply of the 15-point fillings and `R5.last4` in [Slots.lean](formal/Frames/Slots.lean).

A different line at the same v has u = 141. This one is direct. Find `case_d681_141` in the regenerated `Systems27.lean`. Four long integers give the round and three label columns of the triples. The order of triples and the order of the three positions in each triple may change when the generator groups the pair keys. No label information is omitted.

For v = 501, u = 249 the trace selects `six 9`. Here k = 41, δ = 1, m = 83. Since k ≤ 5q and m ≤ 11q+δ this reduces to `four2`. The last column needs the smaller boundary pair v = 69, u = 33. See the worked example on page 10.

## Connect the paper to Lean

| Mathematical step | Files in `formal/Frames` | What to check |
|---|---|---|
| Necessity | [Necessary](formal/Frames/Necessary.lean), [Maximum](formal/Frames/Maximum.lean), [Spectra](formal/Frames/Spectra.lean) | Counting the marked pairs, the largest possible subsystem, and the ambient residue |
| Boundary orders | [Universal](formal/Frames/Universal.lean), [OneFill](formal/Frames/OneFill.lean), [Full](formal/Frames/Full.lean), [Order21](formal/Frames/Order21.lean) | Completions of small equal groups and the exception at 21 |
| Fano plane | [FanoCases](formal/Frames/FanoCases.lean), [FanoUniversal](formal/Frames/FanoUniversal.lean), [Spectra](formal/Frames/Spectra.lean) | Small cases and induction on the outside order |
| Partial and full fillings | [Parts](formal/Frames/Parts.lean), [Panels](formal/Frames/Panels.lean), [JoinParts](formal/Frames/JoinParts.lean) | Omitted rounds and pairs, and the sum of the completion flags |
| Weighted grids | [Columns](formal/Frames/Columns.lean), [Weights](formal/Frames/Weights.lean), [Spread](formal/Frames/Spread.lean), [Slots](formal/Frames/Slots.lean) | Projection bijectivity, marked-point counts and the chosen full filling |
| Hole constructions | [Peel](formal/Frames/Peel.lean), [Reserve](formal/Frames/Reserve.lean), [Nines](formal/Frames/Nines.lean), [Pure](formal/Frames/Pure.lean) | Triple deletion, nine-point holes and cross classes |
| Admissible rows | [Allocate](formal/Frames/Allocate.lean), [Three](formal/Frames/Three.lean), [Four](formal/Frames/Four.lean), [Six](formal/Frames/Six.lean) | Allowed weights, exceptional sums and active cells |
| Induction hypotheses | [Intervals](formal/Frames/Intervals.lean) | `Before` quantifies over *all* smaller admissible m at the same δ. A `Span` establishes a step on an entire interval. |
| Interval rules | [Lower](formal/Frames/Lower.lean), [Middle](formal/Frames/Middle.lean), [Tail](formal/Frames/Tail.lean), [High](formal/Frames/High.lean), [MaskRange](formal/Frames/MaskRange.lean) | Exact conditions both on the orders and on the grid |
| All large parameters | [Outer](formal/Frames/Outer.lean) | Branches `far` for m ≥ 6k+63 and `large` for k ≥ 155 in the rest of the range |
| Finite region | [Windows](formal/Frames/Windows.lean), generated `Window000` through `Window104` and `Cover` | Joining the intervals at fixed k, then consecutive k values for both residues |
| Complete induction | [Embedding](formal/Frames/Embedding.lean) | `step`, strong induction `all`, conversion from m,k,δ, and the final equivalence |

At the level of `Cell` both coordinates use units of six. In `Panel` and `Piece` the private weight still counts sets of six points, but the mark argument counts individual points. A completion flag e = 0 leaves a hole and e = 1 gives a full filling. The lower-level types require the total number of positions and coverage of all required incidences. At the final step the exact count forces uniqueness. This permits combining partial pieces without repeating a separate uniqueness argument at every step.

## Rule names in the numerical files

| Code | Paper notation | Parameters after the rule |
|---|---|---|
| `tiny` | k = 0 | none |
| `max`, `fano`, `direct` | Proposition 7 or Table 4 | none |
| `trip` | Tripling | n in m = 3n+1 |
| `tri2`, `tri3`, `tri4` | T2, T3, T4 | q |
| `four2`, `four3`, `four4` | D2, D3, D4 | q |
| `six`, `tail`, `end` | S, H, E | q |
| `four5` | D5 | q, j |
| `inter` | J | q, j, i |
| `four6`, `tri6` | D6, T6 | q, y, h |
| `mark` | Lemma 12 | mask identifier, d |

The `first_m,last_m` columns in the interval index give the selected disjoint pieces. The `lower,upper` columns give the full range certified by the rule. Several rules may work for a given parameter. The cover chooses one. Each mask identifier is `q-k-r` with r the number of active cells in the fifth column.

## How the computation enters the theorem

* The binary record format is given below. `code/produce.py` translates these records into 27 Lean modules. The direct checker is [Direct.lean](formal/Frames/Direct.lean). The decomposition into piecewise ranges appears in [Slice.lean](formal/Frames/Slice.lean).
* `code/ingredients.py` translates `panels.json` and `holes.json` into the three modules `Rows`, `Cores` and `Holes`. Their checking lemmas are [CertPanel](formal/Frames/CertPanel.lean) and [CertPiece](formal/Frames/CertPiece.lean).
* `code/arrays.py` and `code/profiles.py` supply `Arrays` and `Masks`. No orthogonality or mask claim is assumed from a reference.
* `code/spans.py` generates ten interval modules and `Cover`. The intervals are inclusive. Arithmetic in individual entries is decided in the kernel.
* The remaining small Lean certificate tables are included directly. `base` contains expansion programs and compact data for the corresponding numerical constructions. Some support additional alternative small and prime-order demonstrations from the earlier work. The base suite checks the 41 uniform frames and 21 full systems counted in Table 5.

The interval generator is merely a way to write proof terms. Incorrect hypotheses, missed cases or contradictory bounds would have to pass the same formal checks as handwritten code. The optional numerical checker in `code/reduction.py` uses a different representation of the intervals and explicitly enumerates the attainable sums for the mask rules.

## Finite files and exact checking

The file `data/systems.xz` contains 563 resolutions in the order of the direct index. Decompress the XZ stream. Each record starts with v and u as unsigned 16-bit integers in little-endian order. Read v(v−1)/2 point labels in class order, using one byte each for v ≤ 255 and two bytes in little-endian order otherwise. Split the labels into classes of v entries and then into consecutive triples. Point labels begin at zero, with the first u marked. Require the stream to end at a record boundary.

The file `data/panels.json` contains 53 local frames and 12 uniform cores. Each record gives the list of weights, the numbers of marked points in the groups and the lists of triples by class. A group of weight w has 6w points. Zero padding may be discarded. The parameters (g,n) = (6,4) and (6,5) also occur in the separate uniform frame list. In `data/holes.json` the fields are s, the private marked count, c, the common marked count and the lists of triples by class. There are ten odd cases of Lemma 8(iv), two fillings on 51 points and three others with a hole of order fifteen.

The direct checker packs columns of labels in natural numbers with 19 bits per entry. A round–point incidence in a full system has key 1+rv+x for round r and point x. Orient an unordered pair as (x,x+d) modulo v with 1 ≤ d ≤ (v−1)/2. Its key is 1+(d−1)v+x. Both families must exhaust 1 through v(v−1)/2. At the largest direct order v = 681, both counts are 231,540, below 2¹⁸. To test a digit x below 2¹⁸ for x < t, add 2¹⁸−t for 0 ≤ t ≤ 2¹⁸ and check whether bit 18 is zero. No carry crosses the digit boundary.

The proof traces every nonzero output of the comparison network to an input. An exact equality in the kernel proves that all target keys appear. For larger targets the proof splits the list into intervals and traces the extraction of sublists. For frames and partial fillings it uses ordered pairs with additional entries for the missing rectangles and diagonal. The proof checks that the additional entries cannot supply any required key. Counts then force uniqueness. The program that discovers a schedule has no role in the validity of this check.
