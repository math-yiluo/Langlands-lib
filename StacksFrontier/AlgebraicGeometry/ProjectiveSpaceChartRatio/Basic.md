# Pullback of standard projective coordinates

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let k be a commutative ring, `f : X → Spec k`, and `s₀, …, s_n` global sections of an invertible module L generating it on stalks. The map `toPolynomialModel` is the morphism from those sections transported to `Proj k[T₀, …, T_n]`. It lies over f, and the nonvanishing open `X_(s_i)` maps into `D₊(T_i)` by `nvCover_le_preimage_basicOpen_toPolynomialModel`.

`chartPullback_eq` identifies the induced map `k[Y_j : j ≠ i] → Γ(X_(s_i), 𝒪_X)` as evaluation at `Y_j = s_j/s_i`, with constants pulled back through f. The coordinate computation `appLE_coordFracAt_chart` uses the integral-model ratio formula and the fact that changing coefficients sends `T_j/T_i` to the corresponding fraction (`chartBaseChange_coordFracAt`). The constant computation `appLE_coeffToAway_chart` uses the factorization over `Spec k`; the two computations determine the polynomial homomorphism.

For a k-module with a basis indexed by `{0, …, n}`, `toProjectiveSpaceOfModule_comp_eq_toPolynomialModel` identifies the morphism into the projective space of the module with this model using the chosen basis and the polynomial comparison. The chart formula does not require k to be a field.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceChartRatio/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 25 declarations of the source file 23 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpaceChartRatio.chartPullback_apply`, `Stacks.ProjectiveSpaceChartRatio.coordFrac_eq_coordFracAt`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
