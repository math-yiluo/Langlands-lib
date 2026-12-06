# Affine global sections of a pullback adjoint transpose

Module `StacksFrontier.AlgebraicGeometry.TwistChartLocality.AdjointSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For φ : R → T, a module F on Spec R, a module G on Spec T and g : F → (Spec φ)_*G, `transpose φ F G g` is the adjoint transpose (Spec φ)^*F → G, characterized by the adjunction unit (`unit_comp_pushforward_transpose`). Its map on global sections composed with the canonical map on sections is Γ(g) (`moduleSpecΓ_transpose_specSectionsMap`). When F is quasi-coherent, it sends 1 ⊗ m to Γ(g)(m) under the identification of the global sections of the pullback with T ⊗_R Γ(F) (`moduleSpecΓ_transpose_tmul`), so through that identification it equals any T-linear map e : T ⊗_R Γ(F) → Γ(G) with e(1 ⊗ m) = Γ(g)(m) (`moduleSpecΓ_transpose_eq`).

`isIso_transpose_of_isIso_extension`: if F and G are both quasi-coherent and such an e is an isomorphism, so is the transpose. The proof uses the affine criterion detecting isomorphisms on global sections.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistChartLocality/AdjointSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
