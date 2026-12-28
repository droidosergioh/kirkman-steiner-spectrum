# Sources and scope of reuse

This file records provenance for the proof package. The literature comparison and the proof verification address different questions. Successful verification alone gives no information about priority.

## Problem and constructions

* [D. R. Stinson, A survey of Kirkman triple systems and related designs](https://doi.org/10.1016/0012-365X(91)90294-C), Discrete Mathematics 92 (1991), 371–393. The attribution to Problem 4 follows the explicit identification on page 2 of the next preprint.
* [P. J. Dukes and E. R. Lamken, full preprint](https://arxiv.org/pdf/2110.07874), [journal publication](https://doi.org/10.1002/jcd.21844). The theorem numbers below refer to the open preprint. Theorem 1.1 already settles the entire v = 2u+1 boundary. Theorem 1.2 leaves three possible exceptions on the v = 2u+3 boundary. Section 3 describes the marked frames and the four-group case. Theorem 4.8 uses the three-point completion. Proposition 5.6 gives the known large-v ranges. The discussion following Theorem 5.7 and the conclusion describe the remaining existence problem. The full formalization supplies its own proofs of all ingredients it uses.
* [R. Rees and D. R. Stinson, On the existence of Kirkman triple systems containing Kirkman subsystems](https://cs.uwaterloo.ca/~dstinson/papers/J87.pdf). This establishes an important related spectrum with a stronger requirement on the subsystem. The main formal theorem has no dependency on this article.
* [R. M. Wilson, Constructions and uses of pairwise balanced designs](https://ir.cwi.nl/pub/13078/13078D.pdf#page=26). The weighted construction follows the general method of replacing master blocks by local designs. Here the number of marks varies independently of each point's weight subject to local frame restrictions.
* Prior results about small orders include [Colbourn and Ling](https://combinatorialpress.com/article/jcmcc/Volume%20043/vol-043-paper%201.pdf) and [Kokkala and Östergård](https://doi.org/10.1016/j.disc.2020.111960). No novelty claim is made for all the individual finite orders in the data.

## Orthogonal arrays

The normalized finite arrays for orders 12, 14 and 15 in `data/orthogonal.json` use numerical designs tabulated in the [SageMath database of small combinatorial designs](https://doc.sagemath.org/html/en/reference/combinat/sage/combinat/designs/database.html). The source is [database.py at revision cd5739da71d8f5bc5e82aef487d7c96cc060bd24](https://github.com/sagemath/sage/blob/cd5739da71d8f5bc5e82aef487d7c96cc060bd24/src/sage/combinat/designs/database.py#L132-L249). Its SHA-256 digest at retrieval was `761494ddc5af3a79e16be01df9a03f6c8feda262edf6dd3767d18c40ec5db721`.

| Order | SageMath entry | Data used |
|---:|---|---|
| 12 | `MOLS_12_5` | First four squares from Brendan McKay's set of five |
| 14 | `MOLS_14_4` | Four squares supplied by Ian Wanless |
| 15 | `MOLS_15_4` | Four squares supplied by Ian Wanless |

For each square independently relabel the symbol in first-row column j to integer j, counting from zero. Keep row and column order. The package uses the resulting incidence data and its own array implementation. See [D. T. Todorov](https://doi.org/10.1002/jcd.21298) for the existence of four mutually orthogonal Latin squares of order 14. Both the checker and the formalization verify the projections on the actual arrays used here.

The arrays at 4, 8, 9 and 27 come from finite fields. Order 20 uses a direct product of orders 4 and 5. The remaining grids use linear forms over residues coprime to six. The coordinate conventions are in the manuscript. All other numerical design data were prepared in this project, including the small ingredients carried over from the earlier maximal and Fano working draft and the overlapping uniform-frame project.

## Software used for checking

| Component | Purpose |
|---|---|
| [Lean 4.37.0](https://github.com/leanprover/lean4/releases/tag/v4.37.0) | Kernel checking and a fresh replay with leanchecker |
| [mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) | Standard mathematical infrastructure and tactics |
| [lean4export](https://github.com/leanprover/lean4export) | Plain-text declaration export, format 3.1.0 in the recorded run |
| [Nanoda](https://github.com/ammkrn/nanoda_lib) | External type checker in Rust, binary 0.4.31 in the recorded run |
| Python standard library and C++17 | Direct incidence calculations, generators and constructor tests |
| TeX Live and Poppler | Typesetting and independent extraction of printed data |

Compiled dependencies are outside the archive. Reproduction instructions and the boundary of each verification appear in [README.md](README.md). [formal/lake-manifest.json](formal/lake-manifest.json) pins the dependency revisions. The code used for the search had additional dependencies, but no search or solver is needed for any reported mathematical check.
