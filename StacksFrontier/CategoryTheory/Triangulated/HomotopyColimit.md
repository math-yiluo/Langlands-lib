# Sequential homotopy colimits and exact functors

Module `StacksFrontier.CategoryTheory.Triangulated.HomotopyColimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sequence `F : ℕ ⥤ D` in a pretriangulated category whose coproduct `S = ∐ F.obj` exists, `StacksIsHomotopyColimit F K` asks for a distinguished triangle `S ⟶ S ⟶ K ⟶ S⟦1⟧` whose first map is, on summand `n`, the coprojection at `n` minus the transition map `fₙ` followed by the coprojection at `n + 1` (the map `1 - fₙ`). The second and third maps are existential, so `K` is determined only up to non-unique isomorphism and no octahedron axiom is used.

By `StacksIsHomotopyColimit.map`, a triangulated functor `G` commuting with shifts carries such a `K` to a homotopy colimit `G(K)` of `F ⋙ G`, provided the image coproduct exists and `G` preserves the coproduct of `F.obj`. The image of the defining triangle is distinguished, and the coproduct comparison isomorphism turns its first map into `1 - G fₙ`, by additivity of `G`; the connecting map is adjusted by the shift comparison of `G`.

The module docstring also announces a refinement recording the coprojections into `K` (a homotopy-colimit cocone); it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [090Z](https://stacks.math.columbia.edu/tag/090Z) | `StacksIsHomotopyColimit` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/HomotopyColimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 3 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Pretriangulated.IsHomotopyColimit` is `CategoryTheory.Pretriangulated.StacksIsHomotopyColimit` here; `CategoryTheory.Pretriangulated.IsHomotopyColimit.map` is `CategoryTheory.Pretriangulated.StacksIsHomotopyColimit.map` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
