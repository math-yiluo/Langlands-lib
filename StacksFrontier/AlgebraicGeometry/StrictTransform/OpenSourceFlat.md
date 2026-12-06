# Local freeness of strict transforms for a flat source

Module `StacksFrontier.AlgebraicGeometry.StrictTransform.OpenSourceFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.freeAtPointOfRank_strictTransformSheaf`: let `f : X ⟶ S` be flat, `I` an ideal sheaf on `S`, `F` a quasi-coherent `𝒪_X`-module and `z` a point of `X ×_S Bl_I(S)`. If `F` is finite locally free of rank `r` on a neighbourhood of the image of `z` in `X`, then the strict transform of `F` (for the blowup and its exceptional ideal) is finite locally free of rank `r` on a neighbourhood of `z`. This is Stacks Tag 080F part (2) made local on the source.

The proof takes an open `W` on which `F` is finite locally free of rank `r`. The restriction of `F` to `W` is flat over `S`, because `W → S` is flat, so the quotient map defining its strict transform is an isomorphism (`isIso_strictTransformSheaf_quotient_of_flat_at_exceptional`) and that strict transform is the pullback of `F`. `Stacks.StrictTransform.sheafRestrictIso`, applied to the open immersion `j : W ×_S Bl_I(S) ⟶ X ×_S Bl_I(S)`, identifies it with the pullback along `j` of the strict transform of `F`. The point `z` lies in the image of `j` by the universal property of the pullback, and freeness is carried back along `j`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StrictTransform/OpenSourceFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
