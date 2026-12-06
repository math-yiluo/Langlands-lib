# Direct image of module sheaves is a right adjoint

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChange.Sections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of schemes `ψ : Y ⟶ Z`, `isRightAdjoint_pushforward_toRingCatSheafHom` states that pushforward on module sheaves along the morphism of structure sheaves is a right adjoint. It obtains the instance from the pullback–pushforward adjunction on scheme modules. There is no flatness hypothesis. The preservation of finiteness of sections by flat base change and the auxiliary results announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChange/Sections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.FlatBaseChange.appLE_top_topIso_hom`, `Stacks.AlgebraicGeometry.FlatBaseChange.isIso_pullbackObjUnitToUnit`, `Stacks.AlgebraicGeometry.FlatBaseChange.module_finite_baseModule_iff`, `Stacks.AlgebraicGeometry.FlatBaseChange.module_finite_of_ringEquiv`, `Stacks.AlgebraicGeometry.FlatBaseChange.module_finite_sections_preimage_of_flat`, `Stacks.AlgebraicGeometry.FlatBaseChange.noetherianSpace_opens`, `Stacks.AlgebraicGeometry.FlatBaseChange.topIso_hom_appLE_top_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
