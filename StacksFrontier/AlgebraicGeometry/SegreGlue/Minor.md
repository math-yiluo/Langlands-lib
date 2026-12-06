# Minor identities on the Segre chart overlaps

Module `StacksFrontier.AlgebraicGeometry.SegreGlue.Minor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In the Segre ring on variable sets `X`, `Y` over a commutative ring `R`, `genSub_mul_genSub_comm` is the two-by-two minor relation (xᵢyⱼ)(xᵢ′yₖ) = (xᵢyₖ)(xᵢ′yⱼ): both sides are the monomial xᵢxᵢ′yⱼyₖ of the ambient polynomial ring. Since the basic open of a product is the intersection of the basic opens, `inf_basicOpen_genSub_le_swapLeft` and `inf_basicOpen_genSub_le_swapRight` give D₊(xᵢyⱼ) ⊓ D₊(xᵢ′yₖ) ≤ D₊(xᵢyₖ) and ≤ D₊(xᵢ′yⱼ).

The substitution at yⱼ sends xᵢxᵢ′ to (xᵢyⱼ)(xᵢ′yⱼ) (`substLeftGraded_X_mul_X`), and the substitution at xᵢ sends yⱼyₖ to (xᵢyⱼ)(xᵢyₖ) (`substRightGraded_X_mul_X`). Hence the same overlap lies in the basic opens of the images of xᵢxᵢ′ under the substitutions at yⱼ and at yₖ (`inf_basicOpen_genSub_le_substLeft`, `inf_basicOpen_genSub_le_substLeft'`), and of yⱼyₖ under those at xᵢ and at xᵢ′ (`inf_basicOpen_genSub_le_substRight`, `inf_basicOpen_genSub_le_substRight'`); `X_mul_X_mem` places xᵢxᵢ′ in degree two. `crossComm_substLeftGraded` and `crossComm_substRightGraded` repackage `substLeft_mul_comm` and `substRight_mul_comm` as the property `CrossComm` of the two substitutions. The statements about opens take the Segre grading as a `GradedAlgebra` instance hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreGlue/Minor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
