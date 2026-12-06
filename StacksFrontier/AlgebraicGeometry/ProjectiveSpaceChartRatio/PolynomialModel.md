# Projective maps from evaluation on chart functions

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.PolynomialModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme Y, a ring map `κ : k → Γ(Y, 𝒪_Y)` from a commutative ring, and `n + 1` functions `r_i` generating the unit ideal, evaluation `T_i ↦ r_i` defines a morphism `Y → Proj k[T₀, …, T_n]`. The irrelevant ideal maps to the unit ideal by `map_irrelevant_eval₂Hom_eq_top`, since each `T_i` has degree one. The two projections of the map are its coefficient map induced by `κ` and its integral-model map given by the same family `r_i` (`fromOfGlobalSections_comp_projToSpecCoeff` and `fromOfGlobalSections_comp_coordinateProjMap`).

For X over `Spec k` with an invertible module and a stalkwise generating tuple s, `ι_toPolynomialModel` identifies the map on `X_(s_i)` with the morphism of the evaluation `T_j ↦ s_j/s_i` on that open. The proof compares the projections to the base and the integral model; by `hom_ext_polynomialModel` these determine the map because the polynomial model is their fibre product over the terminal scheme. The evaluation here uses all `n + 1` homogeneous coordinates, including the ratio `s_i/s_i = 1`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceChartRatio/PolynomialModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
