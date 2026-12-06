# Higher direct images along an affine morphism

Module `StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.Quasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be affine and `F` a quasi-coherent module on `X`. `isZero_rightDerivedNat_pushforward_of_isAffineHom` gives `Rⁿ f_* F = 0` for `n > 0` in Mathlib's `ℕ`-indexed `rightDerived`. It transports the `ℤ`-indexed vanishing of [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC) through the comparison of the two index conventions.

`isQuasicoherent_rightDerivedPlus_pushforward_of_isAffineHom` proves quasi-coherence of `Rᵖ f_* F` in every integer degree `p`, the affine case of [Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ): negative and positive degrees vanish, and degree zero is the direct image, which is quasi-coherent for affine morphisms ([Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)). The comparison isomorphism transfers the result to the `ℕ`-indexed right derived functors in `isQuasicoherent_rightDerivedNat_pushforward_of_isAffineHom`.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.3.2 | `isZero_rightDerivedNat_pushforward_of_isAffineHom` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineCohomologyVanishing/Quasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
