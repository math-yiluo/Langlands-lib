# Gradings on homogeneous submodules and their quotients

Module `StacksFrontier.Algebra.DirectSum.GradedSubmodule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An internally graded module (ℳ : ι → Submodule R M with a `DirectSum.Decomposition`) gives an induced grading `Submodule.inducedGrading` on a submodule p: its degree-i part is the preimage of ℳ i under the inclusion. The quotient grading `Submodule.quotientGrading` on M ⧸ p uses instead the image under the quotient projection. The induced pieces are independent whenever the ℳ i are (`inducedGrading_iSupIndep`), and the quotient pieces always span (`quotientGrading_iSup_eq_top`). When p is homogeneous, meaning that each component of every element of p belongs to p, the induced pieces also span (`inducedGrading_iSup_eq_top`) and the quotient pieces are independent (`quotientGrading_iSupIndep`), so the direct sum decompositions restrict and descend, giving `Submodule.inducedGrading.decomposition` and `Submodule.quotientGrading.decomposition`.

A second construction `inducedGrading.decompositionOfEqISup` takes a submodule given as the supremum of an independent family and makes the corresponding induced pieces into its decomposition. Auxiliary lemmas show that graded linear maps commute with taking components (`DirectSum.coe_decompose_apply_map`) and that a sum of other graded pieces has zero component in the omitted degree (`DirectSum.coe_decompose_apply_eq_zero_of_mem_iSup_ne`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DirectSum/GradedSubmodule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
