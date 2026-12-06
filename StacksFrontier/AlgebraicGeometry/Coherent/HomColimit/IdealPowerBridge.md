# Quasi-coherence of ideal-power multiples

Module `StacksFrontier.AlgebraicGeometry.Coherent.HomColimit.IdealPowerBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let I be ideal-sheaf data on a scheme X, n a natural number and M a quasi-coherent `𝒪_X`-module. The instance `Stacks.AlgebraicGeometry.IdealPowerColimit.isQuasicoherent_idealPowerMultiple` says that the subsheaf `I ^ n • M` of M (`idealPowerMultiple I n M`) is quasi-coherent.

Proof: for quasi-coherent M, `I ^ n • M` equals the subsheaf cut out by the compatible family `U ↦ I(U)ⁿ • Γ(M, U)` on the affine opens, and a subsheaf cut out by such a family is quasi-coherent.

The module docstring also announces the identification of `idealPower I.unitSubmodule n` with `I ^ n • 𝒪_X`, the sections of the annihilator subsheaf over an affine open, and Artin–Rees (Tag 01YA) restated for ideal-sheaf data; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/IdealPowerBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.IdealPowerColimit.exists_ideal_pow_smul_inf_eq_ideal`, `Stacks.AlgebraicGeometry.IdealPowerColimit.idealPow_smul_idealPowerAnnihilator_affineOpen`, `Stacks.AlgebraicGeometry.IdealPowerColimit.idealPowerAnnihilator_monotone`, `Stacks.AlgebraicGeometry.IdealPowerColimit.idealPowerAnnihilator_obj_affineOpen`, `Stacks.AlgebraicGeometry.IdealPowerColimit.idealPowerMultiple_one_eq_unitSubmodule`, `Stacks.AlgebraicGeometry.IdealPowerColimit.idealPower_unitSubmodule`, `Stacks.AlgebraicGeometry.IdealPowerColimit.instIsQuasicoherentStructureModule'`, `Stacks.AlgebraicGeometry.IdealPowerColimit.mem_idealPowerAnnihilator_affineOpen`, `Stacks.AlgebraicGeometry.IdealPowerColimit.obj_idealPower_affineOpen`, `Stacks.AlgebraicGeometry.IdealPowerColimit.res_mem_idealPower`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
