# Inclusions and restriction of modules for a graded tensor product

Module `StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleTensorInclusion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For differential graded algebras `C,D` over a commutative ring `R`, `DifferentialGradedAlgebra.tensorIncludeLeftHom` and `tensorIncludeRightHom` are the differential graded algebra homomorphisms into the graded tensor product given by `c ↦ c ⊗ 1` and `d ↦ 1 ⊗ d`. They preserve the grading because the unit has degree zero and commute with the differential by the tensor differential formula and `d(1)=0`.

For homogeneous `c,d`, reversing the product of their images introduces `(−1)^(|c||d|)` (`includeRight_mul_includeLeft`). The lemmas `op_includeLeft_mul_op_includeRight` and `op_includeLeft_smul_op_includeRight_smul` express the sign relation in the opposite ring and on a right tensor-product module. The lemma `op_tmul_eq_includeRight_mul_includeLeft` writes an opposite pure tensor as a product of opposite factor images. The constructions `DifferentialGradedModule.tensorRestrictLeft` and `tensorRestrictRight` restrict a right differential graded module along these two inclusions.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Endomorphism/BimoduleTensorInclusion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
