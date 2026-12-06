# The open cover of a pushout along open immersions

Module `StacksFrontier.AlgebraicGeometry.LimitDescentGlueing.GlueingAux4`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f₁ : Z ⟶ X and f₂ : Z ⟶ Y be open immersions. `AlgebraicGeometry.opensRange_pushout_inl_sup_inr` says that the images of the two legs of the pushout of f₁ and f₂ cover the pushout, and `AlgebraicGeometry.opensRange_pushout_inl_inf_inr` that their images intersect exactly in the image of Z under f₁ followed by the first leg. The proofs apply the pointwise cover and identification descriptions for a locally directed colimit of open immersions to the span; a point in both images is identified over Z, since the span has no morphism between its outer objects.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitDescentGlueing/GlueingAux4.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
