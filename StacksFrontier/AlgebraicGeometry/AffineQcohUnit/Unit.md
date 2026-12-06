# The unit on quasi-coherent modules over an affine direct-image ring

Module `StacksFrontier.AlgebraicGeometry.AffineQcohUnit.Unit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism f : X → S and a sheaf G of f_*𝒪_X-modules whose restriction of scalars to 𝒪_S is quasi-coherent, `presentationPushforwardRestrictCompareRing` supplies a presentation of its restriction over every affine open V of S, as a module over the corresponding direct-image ring. The preimage of V is affine, so f restricts to a morphism of affine schemes; the restriction is quasi-coherent after restriction of scalars (by Stacks Tag 0H88 on V), and `RestrictEquivalence.presentationOfIsoSpec` produces the presentation.

For G quasi-coherent over f_*𝒪_X, `isIso_unit_app_of_isQuasicoherent` proves that the unit of the adjunction of Tag 01SB (the left adjoint of direct image over f_*𝒪_X, against direct image) is invertible at G; this is the hypothesis `hunit` of the reduction of Tag 01SB. Restriction of scalars to 𝒪_S keeps G quasi-coherent, invertibility of the unit is local on S, and over an affine open the presentation above lets `PushforwardColimits.isIso_unit_app_of_presentation` apply.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineQcohUnit/Unit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
