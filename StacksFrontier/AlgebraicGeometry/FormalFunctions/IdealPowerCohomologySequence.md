# Cohomology of the ideal-power short exact sequence

Module `StacksFrontier.AlgebraicGeometry.FormalFunctions.IdealPowerCohomologySequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `X`, `cohomologyDeltaFunctor` is the cohomological `δ`-functor `Hᵖ(X, −)` into modules over `Γ(X, 𝒪_X)`. It is obtained by right deriving the additive global-sections functor on `𝒪_X`-modules, a category with enough injectives.

For an ideal sheaf `I` and module `F`, put `Fₙ = IⁿF` and `Qₙ = F/Fₙ`. The connecting map `idealPowerδ` is the middle arrow `δₙ` in

`Hᵖ(X, Fₙ) → Hᵖ(X, F) → Hᵖ(X, Qₙ) → Hᵖ⁺¹(X, Fₙ) → Hᵖ⁺¹(X, F)`.

The three interior terms are exact by the `δ`-functor exactness axioms, giving in particular `ker_cohomology_idealPowerQuotient_eq_range` at `Hᵖ(X, F)`. For `n ≤ m`, `idealPowerδ_naturality` states that applying the quotient transition `Qₘ → Qₙ` before `δₙ` is the same as applying `δₘ` and then the cohomology map of `Fₘ ↪ Fₙ`. This is naturality applied to the morphism of the two short exact sequences.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FormalFunctions/IdealPowerCohomologySequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
