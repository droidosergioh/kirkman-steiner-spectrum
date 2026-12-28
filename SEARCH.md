# Locating and checking the finite witnesses

The mathematical proof uses positive examples. A heuristic, a search budget and the absence of a match in a particular symmetry class have no evidentiary role in a negative claim. All exclusions in the main theorem follow from the counting argument.

## Direct systems in two forms

The generator of Lean certificates reads the full data in `data/systems.xz`. The last section of [PROOF-GUIDE.md](PROOF-GUIDE.md) specifies its binary format. An alternative text encoding is `data/seeds.txt.xz`. The latter is a different representation of the same schedules. It was obtained by recognizing actions on the final labels and checking exact reconstruction. Of the 563 direct systems, 506 have short representations with nontrivial cyclic development. The other 57 are stored literally. This statement concerns the supplied encodings, with no attempt to determine the full automorphism groups.

The standalone expander needs just the text stream and Python.

```sh
python3 -I -B -O code/expand_seeds.py --compare data/systems.xz
python3 -I -B -O code/expand_seeds.py --case 681 141 --export direct.csv
python3 -I -B -O code/verify_csv.py 681 141 direct.csv
```

The first command expands 1,030,694 representatives into 3,903,784 triples, tests every class and all 11,711,352 pairs, and compares every expanded byte. Omit `--compare` to work entirely from the text encoding. The expected digest of the *uncompressed* full stream is

```text
84e72a65ad155b6c3302efca18dad7ce246ee4a86c93d5cfc1f111753338b59c
```

The reverse conversion `python3 -B code/seed_codec.py --out fresh.txt.xz` detects a candidate action by aligning positions in the first two classes. It requires the cycles and classes to be in the prescribed order, then it checks reconstruction. Compare decompressed streams if using a different version of the XZ compressor.

### Text format

A header `K v u p f t` describes v points, u marked points, an action of odd order p, f fixed points and t marked fixed points. All indices start at zero. Put a = u−t and n = v−f. The permutation has the following four consecutive regions.

| Labels | Action |
|---|---|
| 0 through a−1 | Rotate successive marked p-tuples forward by one |
| a through u−1 | Fix individually |
| u through u+n−a−1 | Rotate successive unmarked p-tuples forward by one |
| u+n−a through v−1 | Fix individually |

After the header come n/(2p) lines beginning with `C` and (f−1)/2 lines beginning with `F`. On each line read the remaining integers in consecutive triples, without reordering.

* A `C` line represents a class orbit. Write down the listed class and then its successive images up to exponent p−1.
* An `F` line represents an invariant class. For each triple in turn append its p images starting at exponent zero, except that a setwise invariant triple is appended only once with the orientation shown. Use the resulting list as a single class.
* The literal case p = 1 has f = v and t = u. It contains only `F` lines.

At (681,141) the header is `K 681 141 21 177 15`. There are 12 representative moving classes and 88 fixed classes. Every moving class needs 227 representative triples. Every fixed class has eight full triple orbits and 59 invariant triples. Thus 12·227 + 88·67 = 8,620 representatives produce the stated resolution.

## How we searched for a cyclic system

The action acts simultaneously on the points and on the parallel classes. During the search, a moving cycle of length p is represented by its index i. A point on that cycle is (i,z) for a residue z modulo p. Write b = (v−f)/p and q = b/2. Keep the f fixed points distinct and start with a Kirkman system on them. Its marked points must already be closed. This inner fixed system may be an earlier input.

1. **Choose the projected triples.** Each fixed class uses one class of the fixed system and some invariant collections of moving triples. A triple across three different moving cycles may run through all p translates inside this class. At p = 3 a moving cycle itself may be a triple. In each of q remaining class representatives, each fixed point has one incident triple with two moving points. Across the q representatives that fixed point encounters every moving cycle once. This gives a perfect matching of the b indices for each fixed point. Each representative also needs (pb−2f)/3 triples on moving points only.
2. **Control multiplicities.** Across different moving cycles every pair of indices needs p edges in the orbit list. The edge differences must eventually be all p residues. Within one cycle every nonzero difference up to sign must be covered, with the appropriate contribution from any invariant triple. Use local changes of triples and switches in matchings to repair the index multiplicities. Reject triples with exactly two marks throughout.
3. **Assign classes.** Split the edges and ordinary triples among the q class representatives. Every representative needs p occurrences of each moving index and one occurrence of each fixed point. This can be treated as a small integer feasibility problem. In some instances we used a constraint solver, in others a direct search with propagation.
4. **Lift to residues.** For every incidence of a moving index in a class choose a residue. Require all p residues at that index in the class. For every ordered choice of two different cycle indices require all p differences exactly once, fixing the order of the indices to avoid counting both signs. Inside a cycle identify opposite differences. The differences around any triangle must sum to zero. A fixed class with a full orbit of a triple can take the first residue zero.
5. **Develop and test.** Expand all images of the proposed triples. Add the fixed system. Verify the resulting schedule from scratch. Retain the full classes. The proof uses only this final step's positive data.

For the lift at order three, one Boolean indicator for each possible trit permits an exact satisfiability formulation. For larger odd orders one useful search state records the offsets and edge differences separately, keeping their signed linear relations exact. Repeated values in an all-different list create a penalty. A correction at a repeated value can be propagated with opposite sign to another term in the same relation and then to a repeated value in the next list. The local search tries paths of such repairs with occasional restarts. A failure only leads to trying another state or another action.

A practical difficulty is attaining many simultaneous multiplicities, even when the average number of choices is large. Trying several possible values of f and t can be more useful than increasing a single search budget. The lift and the projected problem can each fail independently. No stochastic part is required to reproduce the proofs.

## Smaller ingredients

For a directly searched marked frame, the objects to cover are pairs from different groups and incidences of a class with a point outside its missing group. A candidate is a triple plus its class, or a full orbit of these under symmetry. Discard any candidate that uses two points from a group, misses the marking test or repeats a required incidence inside its orbit. An exact cover of the remaining list gives a frame. We also used projected searches and residue lifts similar to the direct-system search.

The extra starter `paper/frame4.txt` describes four groups of twelve points. Each six-digit string is a triple read in successive pairs of digits. A point has label 12i+3c+z with 0 ≤ i,c < 4 and z modulo three. Mark c < 2. Let τ add one to z. On the first three groups ρ sends i to i+1 modulo three, preserving c,z. On the last group it adds entry c of (0,1,2,1) to z. For each of rows 0 and 1 apply τʲ for j = 0,1,2 to get six classes in all, missing group 3. For each of rows 2 and 3 apply ρⁱτʲ for i,j = 0,1,2 to get eighteen classes in all, each missing group i. Row breaks with a blank index continue the preceding row. The expanded schedule has 24 partial classes, 288 triples and 864 intergroup pairs. The script `code/paper_check.py` compares these triples with the supplied frame and also develops the separate order-27 seed from the printed page.

Unmarked holes of size 9 or 15 can come from reserving a group of size 6 or 12 and adjoining a common triple. The private groups use the partial fillings of Section 4. In the marked 51-point examples one can search for a system with a prescribed 15-point Kirkman subsystem and a closed set of size 7 or 9 meeting that subsystem in 1 or 3 points. Remove all triples internal to the reserved set. The file `data/holes.json` supplies the partial fillings directly.

## Selecting the finite cover

Start at the smallest uncovered m. Among all usable intervals containing it, choose one reaching furthest to the right. Fixed tie priorities make the selection deterministic. If no such interval applies, require a direct input and increment m by one. This produces the 3,104 entries in `indices/intervals.csv` for the chosen catalog of rules. The count 563 is relative to that catalog. It is not a lower bound on the number of cases any proof must treat directly.

`code/reduction.py` takes a second approach. It deletes every integer supported by any allowed rule and recovers precisely the direct input list. The formal proof does not need any correctness property of the selection procedure. It only uses the generated proofs for the selected intervals and the checked joins between their endpoints.
