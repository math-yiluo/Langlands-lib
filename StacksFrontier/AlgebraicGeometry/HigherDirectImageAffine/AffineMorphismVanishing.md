# Vanishing of higher direct images for affine morphisms

Module `StacksFrontier.AlgebraicGeometry.HigherDirectImageAffine.AffineMorphismVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism `f : X ⟶ S` and a quasi-coherent module F on X, `Stacks.AlgebraicGeometry.HigherDirectImageAffine.isZero_higherDirectImage_of_pos` shows that the higher direct images `R ᵖ f_* F` vanish for p > 0 (Tag 01XC); it is deduced from `isZero_higherDirectImage_natDegree`, the same vanishing for a degree given as a natural number and an alias of `Stacks.AffineHigherDirectImage.isZero_rightDerivedPlus_pushforward_nat`. In that proof the higher direct image is the sheafification of V ↦ Hᵖ(f⁻¹V, F), and the affine opens of the target form a basis on which this presheaf vanishes, their inverse images being affine. Hence `isQuasicoherent_higherDirectImage_of_isAffineHom` makes the higher direct images quasi-coherent in every integer degree: the positive and negative degrees vanish, and degree zero is ordinary direct image, which preserves quasi-coherence since an affine morphism is quasi-compact and separated. The result does not assume that the target is affine.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 9.2.2 | `isQuasicoherent_higherDirectImage_of_isAffineHom` | clause a), special case |
| EGA | I 9.5.1 | `isQuasicoherent_higherDirectImage_of_isAffineHom` | special case |
| SGA | 3 I 6.6 | `isQuasicoherent_higherDirectImage_of_isAffineHom` | special case |
| SGA | 3 III 0.13 | `isQuasicoherent_higherDirectImage_of_isAffineHom` | special case |
| SGA | 3 VIB 11.0 | `isQuasicoherent_higherDirectImage_of_isAffineHom` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HigherDirectImageAffine/AffineMorphismVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
