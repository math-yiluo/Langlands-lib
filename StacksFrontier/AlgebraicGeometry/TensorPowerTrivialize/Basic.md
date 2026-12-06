# The linear trivialization given by a nonvanishing section

Module `StacksFrontier.AlgebraicGeometry.TensorPowerTrivialize.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme module M, `Stacks.TensorPowerTrivialize.resTop` restricts a global section to an open, compatibly with further restriction (`res_resTop`); restricting a multiple `a · u|_W` gives the multiple of `u|_{W'}` by the restriction of `a` (`map_smul_resTop`). `smulSpan` is the linear map of multiplying a function on W by the restricted section `u|_W`.

If M is invertible and `W ⊆ X_u`, this linear map is bijective and gives `trivEquiv`, an equivalence `𝒪_X(W) ≃ M(W)` over the section ring. Its inverse computes the ratio `m/u`, characterized by multiplication back to m (`trivEquiv_symm_smul`). No affineness of W is assumed. The module docstring also announces a trivialization of M over an open inside `X_u` with basis section `u|_V`, the ratio and basic-open description of other sections, and affine trivializing neighbourhoods for invertible modules and their tensor powers; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorPowerTrivialize/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 8 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.TensorPowerTrivialize.basis_trivializationOfSection`, `Stacks.TensorPowerTrivialize.exists_isAffineOpen_trivialization`, `Stacks.TensorPowerTrivialize.exists_isAffineOpen_trivialization_tensorPowModule`, `Stacks.TensorPowerTrivialize.nonvanishingLocus_inter_eq_basicOpen`, `Stacks.TensorPowerTrivialize.resTop_eq_ratio_smul`, `Stacks.TensorPowerTrivialize.triv_trivializationOfSection`, `Stacks.TensorPowerTrivialize.trivializationOfSection`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
