# Double-line relations in affine blowup charts

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.CaseTwoChart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `x₁, x₂, x₃` generate the maximal ideal `𝔪` of a local ring `A`, and on the chart `A' = A[𝔪/x₁]` write `yᵢ = xᵢ/x₁`. `exists_irreducible_of_chartFraction_mem` describes a maximal ideal `𝔪' ⊇ 𝔪A'` containing `y₃` as `(x₁, y₃, P(y₂))` for a lift `P` of an irreducible `π ∈ κ[y₂]`. `exists_eq_taylor_two` writes a polynomial as `c₀ + d₀(X - c) + (X - c)²T`, and `exists_dvd_iff_X_sub_C_dvd` shows that an irreducible `π` with `π²` dividing a nonzero polynomial of degree at most three is linear.

`exists_hasDoubleLineRelation_of_chart` assumes `y₃² = x₁G` with `G ≡ H(y₂)` modulo `(x₁, y₃)` and `deg H̄ ≤ 3`, and a maximal ideal `𝔪' ⊇ 𝔪A'` at which `B = A'_{𝔪'}` is a Noetherian, integrally closed domain of dimension two, not regular and not in case I. Then `𝔪'` is `κ`-rational, `H̄ ≠ 0`, `(X - c̄)²` divides `H̄`, and for some `μ ∈ B` the generators `x₁, y₂ - c, y₃ + μx₁` satisfy `HasDoubleLineRelation`, and `HasDoubleLineRelationUnit` when `T(y₂)` is a unit. The proof uses that `u² = v(vα + uβ)` forces `u ∈ vB` in an integrally closed domain (`mem_span_singleton_of_sq_eq_mul`): if `H̄` vanished, `B` would be regular, and if `π²` did not divide `H̄`, `B` would be in case I.

`hasDoubleLineRelation_of_sq_eq_cubic_chart` applies this to a relation `x₃² = Σ bₚᵩᵣ xₚxᵩxᵣ`, giving `HasDoubleLineRelation`; `hasDoubleLineRelation_of_sq_eq_mul_chart` applies it to `x₃² = x₁ Σ fₚᵩ xₚxᵩ` and gives `HasDoubleLineRelationUnit`. `hasDoubleLineRelation_of_sq_eq_mul_secondChart` starts from `x₃² = x₂ Σ fₚᵩ xₚxᵩ`: at a maximal ideal `𝔪' ⊇ 𝔪A'` containing `y₂` whose local ring is not in case I, it shows `f₁₁ ∈ 𝔪`, that `𝔪'` is `κ`-rational, and that `y₂, x₁, y₃` satisfy `HasDoubleLineRelation`. These are statements about one chart and one point, under the stated local hypotheses.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/CaseTwoChart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
