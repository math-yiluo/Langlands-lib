# The scheme map induced by a graded ring homomorphism

Module `StacksFrontier.AlgebraicGeometry.ProjTwistChain.MY`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A graded homomorphism ψ from A to B, both ℕ-graded commutative rings, induces a morphism to Proj(A) on the open U(ψ) of Proj(B) where contraction avoids the irrelevant ideal of A. This open is `mapDomain`, the union of D₊(ψ(f)) over homogeneous f of positive degree.

For such f, `mapAwayHom` is the map from D₊(ψ(f)) obtained from A₍f₎ → B₍ψ(f)₎ on degree-zero localizations. The glued map is `mapHom`. The theorem `homOfLE_mapHom` gives its restriction to each chart, and `mapHom_preimage_basicOpen` identifies the inverse image of D₊(f) with D₊(ψ(f)) viewed inside U(ψ). The lemma `mapDomain_hom_ext` says these charts detect equality of morphisms out of U(ψ).

The overlap of two charts is the chart for the product, where compatibility reduces to commutativity of the square of degree-zero localization maps. The inverse-image formulas follow from the affine computation and passage to the open cover.

The rings lie in a common universe. The statement of Tag 01MY part (2) here concerns the induced morphism and inverse images of standard opens. Maps on twists are separate. The module docstring also announces results on the composite of two graded homomorphisms (Tag 01MZ); they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01MY](https://stacks.math.columbia.edu/tag/01MY) | `mapHom_preimage_basicOpen` | part (2), inverse images of standard opens |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.8.1 | `mapAwayHom_compat` | partial |
| EGA | II 2.8.2 | `mapHom` |  |
| EGA | II 2.8.1 | `mapAwayHom_preimage_basicOpen` | (2.8.1.1) |
| EGA | II 2.8.1 | `mapHom_preimage_basicOpen` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistChain/MY.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 15 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjTwistChain.mapAwayHomRes`, `Stacks.AlgebraicGeometry.ProjTwistChain.mapAwayHomRes_ι`, `Stacks.AlgebraicGeometry.ProjTwistChain.mapAwayHom_comp`, `Stacks.AlgebraicGeometry.ProjTwistChain.mapAwayHom_congr`, `Stacks.AlgebraicGeometry.ProjTwistChain.mapDomain_comp`, `Stacks.AlgebraicGeometry.ProjTwistChain.mapHom_preimage_mapDomain`.
- 3 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
