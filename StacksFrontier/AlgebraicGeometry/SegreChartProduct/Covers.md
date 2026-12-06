# Inverse images of standard opens under the Segre projections

Module `StacksFrontier.AlgebraicGeometry.SegreChartProduct.Covers`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The inverse image of D₊(xᵢ) under the glued left projection from the Proj of the Segre ring is the union of the D₊(xᵢyₖ); the inverse image of D₊(yⱼ) under the right projection is the union of the D₊(xₕyⱼ) (`projLeftGlued_preimage_basicOpen`, `projRightGlued_preimage_basicOpen`). Here `R` is a commutative ring, `X` and `Y` index the variables, and the Segre grading and the two total-degree gradings are taken as `GradedAlgebra` instance hypotheses. The proof checks each formula on the charts `D₊(xᵢ'yⱼ)` of the Segre Proj, where the projection is a chart map of homogeneous localizations (`ι_preimage_projLeftGlued_preimage`, `ι_preimage_projRightGlued_preimage`); `inf_eq_inf_of_ι_preimage_eq` and `le_of_ι_preimage_eq_top` turn statements about inverse images along the inclusion of an open into statements about the open, and the charts cover.

The intersection of these unions is D₊(xᵢyⱼ) (`inf_iSup_basicOpen_genSub`). Indeed, if xᵢyₖ and xₕyⱼ both avoid a homogeneous prime, their product avoids it, and the minor relation rewrites the product as (xᵢyⱼ)(xₕyₖ). Thus xᵢyⱼ also avoids it. The reverse inclusion uses the chart indexed by (i,j) in each union. This gives the equality of the intersection of the two preimages with D₊(xᵢyⱼ) (`preimage_inf_basicOpen_eq`); it does not by itself give an isomorphism of the restricted schemes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreChartProduct/Covers.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
