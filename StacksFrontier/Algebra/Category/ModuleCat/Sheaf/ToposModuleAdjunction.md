# Pullback of sheaves of modules is left adjoint to pushforward

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposModuleAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a continuous functor `F : C ⥤ D` of sites and a map of ring sheaves `φ : S ⟶ F_*R`, the instances `Stacks.Sheaves.ModuleAdjunction.presheafPushforward_isRightAdjoint` and `pushforward_isRightAdjoint` supply left adjoints to pushforward on module presheaves and sheaves. The presheaf case uses Mathlib's existence theorem for pullback, and the sheaf case uses sheafification. Both categories are small in the common ring and module section universe; on the target site the sheaf version assumes weak sheafification of abelian groups whose weak equivalences are the locally bijective maps, and the change of rings below assumes the same on its site.

For a ring-sheaf map on one site, `changeOfRingsStructureMap` reads it along the identity functor, so pushforward is restriction of scalars. The left adjoint is `extendScalars`, and `extendRestrictScalarsAdjunction` supplies the adjunction. Extension of scalars is defined only as this left adjoint. The module docstring also announces its description as the sheafification of the sectionwise tensor product and a named pullback–pushforward adjunction; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposModuleAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.ModuleAdjunction.extendScalarsIso`, `Stacks.Sheaves.ModuleAdjunction.pullbackPushforwardAdjunction`, `Stacks.Sheaves.ModuleAdjunction.pushforward_id_eq_restrictScalars`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
