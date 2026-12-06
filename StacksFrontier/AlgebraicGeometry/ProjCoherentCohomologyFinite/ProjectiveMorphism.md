# Coherent higher direct images of projective morphisms

Module `StacksFrontier.AlgebraicGeometry.ProjCoherentCohomologyFinite.ProjectiveMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `R` Noetherian, `isCoherent_rightDerived_of_isProjectiveMorphism` proves `R^q g_* 𝒢` coherent for every `q` whenever `g : Y ⟶ Spec R` satisfies `IsProjectiveMorphism` (a closed immersion `i` of `Y` into `ℙⁿ` over `Spec R`, for some `n`) and `𝒢` is coherent.

`projCompare_inv_comp_projToSpecCoeff` shows that the inverse of the comparison between the base-change model and the `Proj` model of `ℙⁿ_R` carries the coefficient morphism `Proj R[T₀, …, Tₙ] ⟶ Spec R` to the structure morphism of the base-change model, so `g` factors as a closed immersion followed by the coefficient morphism. A relative Leray step replaces `R^q g_* 𝒢` by the higher direct images of the closed pushforward of `𝒢`, which is coherent, along the coefficient morphism. For `n ≥ 1` these are coherent by the projective-space case. For `n = 0`, `isIso_projToSpecCoeff_zero` shows that `ℙ⁰_R ⟶ Spec R` is an isomorphism, so the positive higher direct images vanish and the zeroth is a pushforward of a coherent module.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjCoherentCohomologyFinite/ProjectiveMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
