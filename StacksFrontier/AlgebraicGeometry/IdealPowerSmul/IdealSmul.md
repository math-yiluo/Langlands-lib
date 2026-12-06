# Ideal-power multiples of a quasi-coherent module

Module `StacksFrontier.AlgebraicGeometry.IdealPowerSmul.IdealSmul`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X, a quasi-coherent sheaf of ideals I : `X.IdealSheafData`, a module F on X, and n ≥ 0, `idealPowFamily` is the affine-open family U ↦ I(U)ⁿ • Γ(F, U). If F is quasi-coherent, `isCompatible_idealPowFamily` says that for affine W ⊆ U, the submodule on W is the Γ(X, W)-span of the restrictions of the submodule on U. The proof uses that I(U)ⁿ extends to I(W)ⁿ under restriction, together with generation of Γ(F, W) by restrictions of sections from U.

For quasi-coherent F, gluing this family defines the submodule `idealPowSmul I n F` of F, with the specified sections over affine opens (`obj_idealPowSmul`) and quasi-coherence (`isQuasicoherent_idealPowSmul`). `idealPowFamily_eq_top`: on an affine open where I is the unit ideal the family is everything. On an arbitrary open V, if I(W) is the unit ideal for every affine W ⊆ V, `localSections_idealPowFamily_eq_top` shows that every section on V has the required affine-local membership. The simple section formula is stated on affine opens, not on arbitrary opens.

Monotonicity in the ideal, which the module docstring announces, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IdealPowerSmul/IdealSmul.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.IdealPowerSmul.idealPowSmul_mono_left`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
