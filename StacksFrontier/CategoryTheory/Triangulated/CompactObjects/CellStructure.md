# Cell towers from compact generators

Module `StacksFrontier.CategoryTheory.Triangulated.CompactObjects.CellStructure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsCompactlyGenerated` asks for a family of compact objects whose integer shifts have zero right orthogonal. In a pretriangulated category with coproducts indexed in its morphism universe, given such a family `E` indexed in that universe, `exists_isHomotopyColimit_of_compactlyGenerated` builds a sequence `X n` whose homotopy colimit is any given `X`. The first term and each `Y n` in the distinguished triangle `Y n ⟶ X n ⟶ X (n+1) ⟶ (Y n)⟦1⟧` are coproducts of shifted generators. The first term uses all maps of shifted generators to `X`; each next step cones off all maps of this form into the current stage whose composite to `X` is zero.

`isHomotopyColimit_of_forall_fac_of_forall_eventually_eq_zero` proves, for a family `E` of compact objects whose shifts have zero right orthogonal, the homotopy-colimit criterion for a sequence mapping compatibly to `X`: every map from a shifted generator to `X` must factor through some stage, and a map from one to a stage that vanishes in `X` must vanish after some transition onward. The proof uses finite support in Hom out of a compact object and injectivity of the telescope map `1 − shift` on this Hom group, then tests the comparison from a telescope cone to `X` against the shifted generators. The telescope criterion allows the coproduct size to differ from the Hom universe.

References: Stacks Tags [09SQ](https://stacks.math.columbia.edu/tag/09SQ) and [09SN](https://stacks.math.columbia.edu/tag/09SN).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09SQ](https://stacks.math.columbia.edu/tag/09SQ) | `IsCompactlyGenerated` |  |
| [09SN](https://stacks.math.columbia.edu/tag/09SN) | `exists_isHomotopyColimit_of_compactlyGenerated` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/CompactObjects/CellStructure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
