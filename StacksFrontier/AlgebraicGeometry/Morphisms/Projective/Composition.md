# Composition and a criterion for projectivity

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `j : X ⟶ X'` is an open immersion and `p : X' ⟶ S` is projective, then properness of `j ≫ p` makes `j ≫ p` projective (`isProjective_comp_of_isOpenImmersion_of_isProper`). The separatedness of `p` makes `j` proper, so it is an open immersion with closed image and hence a closed immersion.

Over quasi-compact quasi-separated `S`, `isProjective_iff_isQuasiProjective_and_isProper` characterizes projectivity as quasi-projectivity plus properness. For the converse, factor a quasi-projective morphism as an open immersion into a projective scheme, then apply the preceding result. The forward implication needs no condition on `S`.

For projective `f : X ⟶ Y` and `g : Y ⟶ S` with the same assumptions on `S`, `StacksIsProjective.comp` proves that `f ≫ g` is projective by composing proper and quasi-projective morphisms and applying the criterion. The predicate is bundle-based projectivity, not H-projectivity. The lemmas on the source of a proper morphism that the module docstring lists are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BCL](https://stacks.math.columbia.edu/tag/0BCL) | `isProjective_iff_isQuasiProjective_and_isProper` | (1) |
| [0C4P](https://stacks.math.columbia.edu/tag/0C4P) | `StacksIsProjective.comp` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.5.3 | `isProjective_comp_of_isOpenImmersion_of_isProper` | (ii), special case |
| EGA | II 5.5.3 | `isProjective_iff_isQuasiProjective_and_isProper` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Projective/Composition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.compactSpace_of_isProper`, `AlgebraicGeometry.isQuasiProjective_of_isProjective`, `AlgebraicGeometry.quasiSeparatedSpace_of_isProper`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsProjective.comp` is `AlgebraicGeometry.StacksIsProjective.comp` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
