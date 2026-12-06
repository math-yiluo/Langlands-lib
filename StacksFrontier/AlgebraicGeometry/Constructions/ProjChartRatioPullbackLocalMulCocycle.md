# Composition of section pullbacks from an open

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjChartRatioPullbackLocalMulCocycle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `g, g′ : X₁ → X₀` with `g = g′`, `pullbackSectionHom_congr` identifies their pullbacks of a section over an open U to any `V ⊆ g⁻¹U`, via the induced isomorphism of pullback modules. Equality elimination proves the claim.

For `f : X₂ → X₁`, `g : X₁ → X₀`, and a module M on `X₀`, `pullbackSectionHom_comp_of_le` identifies the successive pullbacks of `x ∈ Γ(U, M)` with its pullback along `g ∘ f`, transported from `(g ∘ f)^*M` to `f^*g^*M`. The resulting sections are global on `X₂`; the statement takes the hypotheses that `g⁻¹U = X₁` and `(g ∘ f)⁻¹U = X₂`, the second of which follows from the first. It does not require `U = X₀`. The proof commutes restrictions past the adjunction unit and the comparison isomorphism, then uses the unit composition identity.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjChartRatioPullbackLocalMulCocycle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
