# Stalk ideals of closed subschemes

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.StalkIdeal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ideal sheaf I on X and a point x of its support, `stalkIdeal` is the kernel of the stalk map 𝒪_{X,x} → 𝒪_{T,x} of the closed immersion of the subscheme T that I defines. If U is an affine open containing x, `stalkIdeal_eq_map_germ` identifies it with the extension I(U)·𝒪_{X,x} of the ideal of sections, by localizing the kernel of the surjective map on sections. For g : Y → X and y in the support of the pulled-back ideal with g(y) in the support of I, `stalkIdeal_comap` identifies the stalk ideal of the pullback at y with the extension of the stalk ideal of I at g(y) along 𝒪_{X,g(y)} → 𝒪_{Y,y}; the proof uses the cartesian square of the two closed subschemes.

`isQuasiRegularIdealSheaf_of_isQuasiRegularImmersion` gives quasi-regularity of the defining ideal sheaf on the target of a quasi-regular closed immersion, by moving affine generators along the open immersion of its coborder. `exists_span_eq_stalkIdeal_isQuasiRegular` then obtains a finite quasi-regular sequence generating the stalk ideal when the closed immersion of I is quasi-regular: the germs of affine generators work, since quasi-regularity is preserved by the flat germ map.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 16.9.2 | `isQuasiRegularIdealSheaf_of_isQuasiRegularImmersion` | partial |
| EGA | IV 16.9.7 | `exists_span_eq_stalkIdeal_isQuasiRegular` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RelativeRegularImmersion/StalkIdeal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
