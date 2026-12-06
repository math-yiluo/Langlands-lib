# The inverse chart bijection for Proj

Module `StacksFrontier.AlgebraicGeometry.ProjAwayChartFactor.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R = ⨁_(n ≥ 0)R_n` be a graded commutative ring and `r ∈ R_d` with `d > 0`. For any scheme Y and ring homomorphism `ρ : (R_r)₀ → Γ(Y, 𝒪_Y)`, `Stacks.AlgebraicGeometry.ProjAwayChartFactor.chartHomEquiv_symm_val` computes the morphism given by the inverse chart bijection as
`Y → Spec Γ(Y, 𝒪_Y) →[Spec ρ] Spec((R_r)₀) →[awayι] Proj R.`
The intermediate `specHomEquiv_symm` formula is the unit of the spectrum–global sections adjunction followed by the spectrum of the ring map. The proof substitutes this formula and identifies the affine chart isomorphism followed by inclusion with `Proj.awayι`. The chart is for any positive homogeneous degree, not just degree one. The module docstring also announces that `Proj.awayι` does not depend on the degree in which the element is presented, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjAwayChartFactor/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjAwayChartFactor.awayι_congr`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
