# Colimits under direct image between affine schemes

Module `StacksFrontier.AlgebraicGeometry.PushforwardColimits.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an isomorphism of schemes `e : Y ≅ Z`, `pushforwardEquiv` makes `e_*` an equivalence of categories of modules with quasi-inverse `(e⁻¹)_*`; the unit and counit come from composition of pushforwards and the identity map. The instance `isEquivalence_pushforward_of_isIso` records that the direct image along any invertible morphism is an equivalence, so it preserves colimits.

For `g : Y ⟶ Z` between affine schemes, `preservesColimit_pushforward_of_isAffine` asserts that `g_*` preserves the colimit of a diagram `D : K ⥤ Y.Modules` whose objects are quasi-coherent, assuming colimits of shape `K` exist in abelian groups, in modules over every commutative ring and in modules on every scheme. The proof factors `g` as `Y ≅ Spec Γ(Y, ⊤) ⟶ Spec Γ(Z, ⊤) ≅ Z`. The middle direct image preserves such colimits by `preservesColimit_pushforward_specMap`, and the two isomorphism factors preserve colimits and quasi-coherence. The shape need not be filtered, but the diagram must be objectwise quasi-coherent.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PushforwardColimits/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
