# The open locus of smoothness of fixed relative dimension

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.GoodLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : X ⟶ S`, ideal sheaf data `T` on `X` and `r : ℕ`, `goodLocus f T r` is the union of opens of `T.subscheme` smooth of relative dimension `r` over `S`. It is smooth of that dimension by locality on the source (`smoothOfRelativeDimension_goodLocus`). Any `z : X` satisfying `SubschemeSmoothAt f T r z` is the image of a point of this open (`exists_mem_goodLocus_of_subschemeSmoothAt`).

If the pullback of another closed subscheme `E` to an open `G` of `T.subscheme` is smooth of relative dimension `r` over `S`, then `subschemeSmoothAt_sup_of_comap` transfers this smoothness to `T ⊔ E` at images of points of `G` lying on `E`. The pullback identifies with an open subscheme of the intersection; the supremum denotes a sum of ideals, not a union of subschemes. Also, `zeroScheme_pullback_eq_comap` identifies the zero scheme of a pulled-back section of an invertible module with the scheme-theoretic inverse image.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/GoodLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
