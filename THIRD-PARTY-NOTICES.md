# Third-party notices

The [software license](LICENSE) covers original code. The [manuscript license](LICENSE-PAPER) covers the paper and the listed supplementary documents. Both apply only to rights available to the author.

The formal sources use Lean 4 and mathlib. The proof export contains declarations from those projects and their dependencies in lean4export format. Their own terms apply. See [dependency versions and licenses](verification/NOTICES.md), the [pinned manifest](formal/lake-manifest.json) and the [license texts](verification/licenses). The checkers and their source distributions are obtained separately.

The manuscript cites the earlier mathematical results it uses. No rights in the cited papers are granted here.

## Orthogonal arrays

The normalized arrays for orders 12, 14 and 15 in `data/orthogonal.json` are based on the [SageMath database of small combinatorial designs](https://github.com/sagemath/sage/blob/cd5739da71d8f5bc5e82aef487d7c96cc060bd24/src/sage/combinat/designs/database.py#L132-L249). The database credits Brendan McKay for the order-12 example and Ian Wanless for orders 14 and 15. [SOURCES.md](SOURCES.md) identifies the entries, normalization and references.

The source database is distributed under GPL-2.0-or-later. The same terms are preserved here for those tables wherever represented, including in the reader, generated Lean arrays and proof export, to the extent copyright applies. See the [GPL version 2 text](verification/licenses/GPL-2.txt). The array definitions are supplied in human-readable form. [The generator](code/arrays.py) constructs their Lean representations. The [reader](reader/README.md) includes its data extraction and build scripts.
