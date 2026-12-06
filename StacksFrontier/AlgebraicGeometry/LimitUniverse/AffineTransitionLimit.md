# Cofiltered scheme limits with independent index universes

Module `StacksFrontier.AlgebraicGeometry.LimitUniverse.AffineTransitionLimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `D : I ⥤ Scheme.{u}` have affine transition maps and a limit cone c, with I cofiltered, locally small, and initially small in the scheme universe. The projections are affine by `isAffineHom_π_app_of_initiallySmall`. Quasi-compact stages give a quasi-compact limit (`Scheme.compactSpace_of_isLimit_of_initiallySmall`). For quasi-compact quasi-separated stages, an affine limit has an affine stage (`Scheme.exists_isAffine_of_isLimit_of_initiallySmall`), and each global function descends to a stage (`exists_appTop_π_eq_of_isLimit_of_initiallySmall`).

The lemma `exists_preimage_eq_of_initiallySmall` descends quasi-compact opens. The lemma `exists_app_map_eq_map_of_isLimit_of_initiallySmall` makes two sections over a quasi-compact stage open equal at a later stage if their pullbacks to the limit agree. For a compatible diagram over S, when `X ⟶ S` is locally of finite presentation and the stages are quasi-compact and quasi-separated, `Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation_of_initiallySmall` factors a map c.pt ⟶ X over S through a stage. The arguments apply the small-index limit theorems after whiskering by a cofiltered initial model; initiality leaves the limit unchanged. The transported statements on nonemptiness, the further ones on opens, affine opens and covers, quasi-affineness, vanishing of sections, global sections as a colimit and equality of morphisms, and the smallness criterion for the index, announced in the module docstring, are not in this file.

References are Tag 01YT for limit methods, Tag 01Z4 for opens and Tag 01Z6 for affineness.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitUniverse/AffineTransitionLimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 11 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
