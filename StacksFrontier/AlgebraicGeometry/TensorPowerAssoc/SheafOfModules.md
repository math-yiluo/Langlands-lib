# Degree-one normalization for tensor powers of a module sheaf

Module `StacksFrontier.AlgebraicGeometry.TensorPowerAssoc.SheafOfModules`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module sheaf L over a sheaf of commutative rings on a site with the stated weak sheafification and local-bijection compatibility for abelian groups, `AlgebraicGeometry.SheafOfModules.tensorPowAddIso_one_right_natCast` identifies the tensor-power addition isomorphism in degrees `(a, 1)`, for `a ∈ ℕ`. It is `tensorPowOneIso` tensored on the left by `L^(⊗a)`, identifying the degree-one factor with L. The proof specializes the nonnegative normalization for an object with a chosen tensor inverse to the monoidal category of module sheaves. This is normalization in degree one; the associativity, unit and commutativity constraints that the module docstring announces are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CU](https://stacks.math.columbia.edu/tag/01CU) | `tensorPowAddIso_one_right_natCast` | canonical multiplication and coherence |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorPowerAssoc/SheafOfModules.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SheafOfModules.tensorPowAddIsoSheaf_natCast`, `AlgebraicGeometry.SheafOfModules.tensorPowAddIso_assoc_natCast`, `AlgebraicGeometry.SheafOfModules.tensorPowAddIso_comm_natCast`, `AlgebraicGeometry.SheafOfModules.tensorPowAddIso_natCast`, `AlgebraicGeometry.SheafOfModules.tensorPowAddIso_zero_left_natCast`, `AlgebraicGeometry.SheafOfModules.tensorPowAddIso_zero_right_natCast`, `AlgebraicGeometry.SheafOfModules.tensorPowNatCongrIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
