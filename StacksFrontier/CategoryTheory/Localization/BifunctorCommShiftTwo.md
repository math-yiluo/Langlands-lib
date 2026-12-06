# Descending two-variable shift compatibility through localization

Module `StacksFrontier.CategoryTheory.Localization.BifunctorCommShiftTwo`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L₁ : C₁ ⥤ D₁` and `L₂ : C₂ ⥤ D₂` be localization functors for morphism properties W₁, W₂ that contain identities, let C₁, C₂, D₁, D₂, E carry shifts by an additive commutative monoid M with L₁ and L₂ commuting with them, and let `G : C₁ ⥤ C₂ ⥤ E` induce `G' : D₁ ⥤ D₂ ⥤ E` in the sense of `Localization.Lifting₂`. `CategoryTheory.Functor.CommShift₂.ofLocalization` shows that if G commutes with the shifts in both variables for a `CommShift₂Setup` h on E (`G.CommShift₂ h`), then so does G′, the sign coherence included. `ofLocalizationInt` is the case M = ℤ with the standard setup `CommShift₂Setup.int` and sign (−1)^(pq), for E preadditive with additive shifts. No compatibility of W₁, W₂ with the shifts is assumed.

`Lifting₂.precompSnd` lifts a bifunctor precomposed in the second variable, given an isomorphism `S ⋙ L₂ ≅ L₂ ⋙ S'`. `bifunctorCommShiftIsoSrc n` assembles the commutation isomorphisms of the functors `G.obj X₁` with the shift by n into one isomorphism of bifunctors, and `bifunctorCommShiftIso n` is its descent to bifunctors on D₁ × D₂ by `lift₂NatIso`. Its components over the images of L₁ and L₂ are computed in `bifunctorCommShiftIso_hom_app_app`, and over the image of L₁ it agrees with Mathlib's one-variable `commShiftOfLocalization` (`bifunctorCommShiftIso_hom_app_image`).

`objCommShift Y₁` takes the components of `bifunctorCommShiftIso` at Y₁ as the commutation isomorphisms of `G'.obj Y₁`. The axioms are checked through `Functor.CommShift.ofConj`, which is `CommShift.ofIso` with the resulting commutation isomorphisms prescribed, applied along an isomorphism from the image of a chosen preimage of Y₁; the choice enters only these proofs. Because the isomorphisms are components of one natural isomorphism, `map_commShift` (naturality in Y₁) holds by construction. `commShift₂_comm_of_lifting₂` proves the sign coherence: on objects in the images of L₁ and L₂ it reduces to the coherence of G, and it extends to all objects because natural transformations out of a localization are determined on the image, first in Y₁ and then in Y₂.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Localization/BifunctorCommShiftTwo.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 16 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.CommShift.ofConj_commShiftIso`, `CategoryTheory.Localization.objCommShift_commShiftIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
