# The ideal-power filtration of a scheme module

Module `StacksFrontier.AlgebraicGeometry.Modules.IdealPowerMultiple`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ideal-sheaf data I and any module M, `idealPowerMultiple` defines the least subsheaf containing I(U)ⁿΓ(M,U) on every affine open U. The affine universal property is `idealPowerMultiple_le_iff`, with the lower bound on sections in `le_idealPowerMultiple_obj`. The infimum construction does not require M to be quasi-coherent.

The lemma `idealPowerMultiple_antitone` shows that the subsheaves decrease with the exponent. For n ≤ m, `idealPowerMultipleMap` is the induced inclusion from IᵐM to IⁿM. The lemmas `idealPowerMultipleMap_comp_ι` and `idealPowerMultipleMap_comp` identify its composite with the inclusion in M and show that the inclusions compose in the expected order. The underlying inclusion `SheafOfModules.Submodule.homOfLE`, with `homOfLE_ι` and `homOfLE_comp`, works for any comparable submodules of a sheaf of modules, and the instance `instCompleteLatticeSubmodule` makes the complete lattice of submodules available on `X.Modules`, which the infimum needs. The file does not identify the affine lower bound as an equality.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Modules/IdealPowerMultiple.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
