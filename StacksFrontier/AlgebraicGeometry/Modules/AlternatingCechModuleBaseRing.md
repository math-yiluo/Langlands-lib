# Affine opens under affine-base change

Module `StacksFrontier.AlgebraicGeometry.Modules.AlternatingCechModuleBaseRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X′ be the pullback of X → Spec A along Spec A′ → Spec A under a ring map A → A′, given as an arbitrary cartesian square `hsq`. For an affine open W of X, `Stacks.Cech.isAffineOpen_preimage_of_isPullback` proves that its inverse image in X′ is affine. Restricting the given cartesian square to W identifies the inverse image with the fibre product of the three affine schemes W, Spec A, and Spec A′. There is no flatness hypothesis. The pushout square of structural ring maps and the transitivity of base change of modules, which the module docstring announces, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/AlternatingCechModuleBaseRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Cech.baseAlgebra`, `Stacks.Cech.baseRingHom_comp_app`, `Stacks.Cech.baseRingHom_eq_ΓSpecIso_inv_appLE`, `Stacks.Cech.isBaseChange_restrictScalars_of_isPushout`, `Stacks.Cech.isPushout_baseRingHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
