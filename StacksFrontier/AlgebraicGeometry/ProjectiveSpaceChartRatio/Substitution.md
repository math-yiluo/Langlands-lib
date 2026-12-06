# Linear substitution for maps to the polynomial projective model

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceChartRatio.Substitution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X → Spec k` with k commutative, and let s and s′ be stalkwise generating tuples of `n + 1` global sections of the same invertible module. Let `ϕ` be a graded endomorphism of `k[T₀, …, T_n]` fixing constants and satisfying the irrelevant-ideal containment for a total Proj map. Suppose `ϕ(T_m) = ∑_l a_ml T_l` and `s′_m = ∑_l a_ml s_l` with scalars acting via the structure map. Then `toPolynomialModel_comp_map_of_sum` gives `φ_s′ = Proj (ϕ) ∘ φ_s`, where `φ_s` denotes `toPolynomialModel`. There is no invertibility requirement on the endomorphism in this statement beyond the stated containment.

On `X_(s_i) ∩ X_(s′_j)`, `s′_m/s′_j` is the substituted ratio multiplied by the common unit `s_i/s′_j`, as proved in `exists_unit_resOfLE_chartRatio_eq`. This is checked by multiplying through by the local trivializing section `s′_j`. The lemma `fromOfGlobalSections_eval₂Hom_unit_mul` shows that rescaling all coordinates by a unit leaves the map unchanged: a homogeneous polynomial of degree d scales by the unit to the power d. The local identities imply the global one through `toPolynomialModel_comp_map` on the refined cover. The specialization `toPolynomialModel_comp_map_basisChangeGradedHom` uses the coefficients of `b′_m` in the basis b and assumes the corresponding relation between the two section families. The module docstring also lists a comparison of immersions for the glued morphism and its polynomial-model reading; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceChartRatio/Substitution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 22 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpaceChartRatio.isImmersion_toPolynomialModel_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
