# The degree-zero base-change square for graded sections

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSituation.GradeZeroBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `g : S′ → S` and a unital graded algebra morphism `Φ : g^*𝒜 → 𝒜′` between the relative Proj algebras, take opens `W′ ⊆ g⁻¹W`. Write `R = Γ(W, 𝒪_S)`, `R′ = Γ(W′, 𝒪_S′)`, and `A₀, B₀` for the degree-zero subrings of the graded section rings. The square `R → A₀, R′ → B₀` with vertical maps `appLE` and the degree-zero section map commutes by `baseHom_gradedBaseChange`: the scalar image is the scalar times the homogeneous unit, and that unit is preserved.

When both opens are affine and `Φ₀` is an isomorphism, `isPushout_gradeZero_baseChange` gives `B₀ ≅ R′ ⊗_R A₀` as the ring pushout, using algebra structures and scalar towers compatible with the indicated maps. The proof identifies `A₀, B₀` linearly with sections of the degree-zero sheaves and applies quasi-coherent section base change, transporting along `Φ₀`. Passing to spectra gives `isPullback_specMap_baseHom_baseChange`; that statement supplies the canonical scalar structures internally. No isomorphism in positive degrees is needed here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSituation/GradeZeroBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
