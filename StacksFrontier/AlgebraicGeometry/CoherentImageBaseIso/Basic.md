# Coherence of higher direct images under a base isomorphism

Module `StacksFrontier.AlgebraicGeometry.CoherentImageBaseIso.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`rightDerivedPushforwardCompIsoHom`: for a morphism of schemes `h : Y ⟶ T`, an isomorphism `e : T ≅ T'` and q ∈ ℕ, there is a natural isomorphism between `e_* ∘ R^q h_*` and `R^q (h ≫ e)_*`. Direct image along an isomorphism is an equivalence of module categories, hence exact, so it commutes with right derived functors; this is applied to the composition isomorphism `(h ≫ e)_* ≅ e_* ∘ h_*`.

`isCoherent_rightDerived_comp_isIso_iff`: if moreover T and T′ are locally Noetherian, h is quasi-compact and quasi-separated, and M is a quasi-coherent `𝒪_Y`-module, then `R^q (h ≫ e)_* M` is coherent if and only if `R^q h_* M` is. Proof: coherence of a quasi-coherent module can be tested after direct image along a closed immersion, such as e, and `R^q h_* M` is quasi-coherent; coherence then transports across the comparison isomorphism.

The isomorphism is the second factor of the composite, which is what allows a result proved over `Spec Γ(T, 𝒪_T)` to be moved back to an affine T.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentImageBaseIso/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
