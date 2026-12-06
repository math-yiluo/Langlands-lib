# Global sections of an inverse image over a spectrum

Module `StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.AffineSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let β : A ⟶ A′ be a homomorphism of commutative rings and N an 𝒪_{Spec A}-module. The global sections of the unit of the inverse-image–direct-image adjunction for `Spec.map β`, read through `pushforwardΓIso`, give `pullbackΓUnit`, an A-linear map from Γ(N, ⊤) to Γ((Spec β)^* N, ⊤) with scalars restricted along β. If N is quasi-coherent, `pullbackΓIso` is an isomorphism A′ ⊗_A Γ(N, ⊤) ≅ Γ((Spec β)^* N, ⊤).

The comparison composes the unit of the tilde–sections adjunction, the global sections of `pullbackTildeIso`, and the inverse image of `Scheme.Modules.fromTildeΓ N`, invertible because N is quasi-coherent. `pullbackΓIso_hom_one_tmul` shows that it sends 1 ⊗ m to the value of `pullbackΓUnit` at m, using `pullbackTildeIso_hom_app_unit_toOpen`, naturality of the adjunction unit and the triangle identity. Elements 1 ⊗ m determine a map out of an extension of scalars, so the transpose of `pullbackΓUnit` equals `pullbackΓIso` and is invertible (`isIso_transposeExtend_pullbackΓUnit`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/AffineSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
