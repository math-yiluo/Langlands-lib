# Twisting and untwisting the dualizing sheaf

Module `StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.TwistUntwistFiniteType`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For invertible L and any module ω, `tensorSheafMulNegOneIso` identifies (ω⊗L)⊗L⁻¹ with ω by associativity and inverse cancellation. In the standing proper curve situation, invertible L is quasi-coherent (`isQuasicoherent_of_isInvertible`) and of finite type (`isFiniteType_of_isInvertible`), being finite locally free of rank one and hence coherent. Its tensor with the dualizing sheaf ωₓ is quasi-coherent (`isQuasicoherent_tensorSheaf_dualizingSheafOverField`). `isCoherent_tensorSheaf_dualizingSheafOverField_of_isFiniteType` makes this tensor coherent if it is of finite type, since the curve is locally Noetherian. Conversely, `isFiniteType_tensorSheaf_dualizingSheafOverField_of_isCoherent` gives finite type of the tensor if ωₓ is coherent. Coherence of ωₓ itself is not an unconditional conclusion of these implications. The module docstring still lists the descent of finite type from ω⊗L to ω, the equivalence of finite type of ωₓ⊗L with coherence of ωₓ, and its reduction to the dualizing-complex property; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/TwistUntwistFiniteType.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 7 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.CohenMacaulayCurveSituation.isCoherent_dualizingSheafOverField_of_isFiniteType_tensorSheaf`, `AlgebraicGeometry.CohenMacaulayCurveSituation.isFiniteType_tensorPowerModule_neg_one`, `AlgebraicGeometry.CohenMacaulayCurveSituation.isFiniteType_tensorSheaf_dualizingSheafOverField_iff_isCoherent`, `AlgebraicGeometry.CohenMacaulayCurveSituation.isFiniteType_tensorSheaf_dualizingSheafOverField_of_isDualizingComplex`, `AlgebraicGeometry.isFiniteType_of_isFiniteType_tensorSheaf_of_isInvertible`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
