# Affine base change for direct images of quasi-coherent modules: the all-affine case

Module `StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Consider a cartesian square with horizontal morphisms q′ : Y′ ⟶ Y and q : T′ ⟶ T and vertical morphisms p′ : Y′ ⟶ T′ and p : Y ⟶ T. If all four schemes are affine and G is a quasi-coherent 𝒪_Y-module, `isIso_baseChangeNatTrans_of_affine` proves that the canonical base-change morphism q^* p_* G ⟶ p′_* (q′)^* G is invertible.

`specSquareOfRingSquare` is the commutative square of spectra of a commutative square of rings. For a pushout square of commutative rings, `isIso_baseChangeNatTrans_specSquare` proves invertibility of the base-change morphism of that square of spectra at every quasi-coherent module. Both sides are quasi-coherent, so it suffices to check global sections. There the inverse images are extensions of scalars and the direct images restrictions of scalars, and `baseChangeNatTrans_app_app_top`, the unit compatibility of the mate on global sections, identifies the map with the comparison of the two extensions of scalars, which is invertible for a pushout.

For the all-affine case, `specSquare` is the square of spectra of global sections, a pushout of rings by Mathlib's `isPushout_appTop_of_isPullback`, and `isIso_of_isIso_specSquare` transports invertibility back along the identifications of each corner with the spectrum of its global sections. The result concerns the direct image of sheaves of modules, not a derived direct image.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
