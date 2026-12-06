# A differential graded bimodule as a right tensor-product module

Module `StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleToTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `M` be a differential graded `(A,B)`-bimodule over differential graded algebras over a commutative ring `R`. The construction `DifferentialGraded.Bimodule.toLeftModule` reads out the left differential graded `A`-module. Transporting that action through graded opposition and the identification `leftUnderlyingEquiv` of underlying modules, and combining it with the given right action of `B`, gives the algebra homomorphism `tensorActionAlgHom` from the graded tensor product `Aᵒᵖ ⊗ B` to the opposite of the algebra of `R`-linear endomorphisms of the underlying module.

The lemma `factorActions_antiCommute` verifies the Koszul commutation relation needed for the graded tensor product. The formula `tensorAction_tmul_formula` gives `x · (a ⊗ b) = (−1)^(|a||x|) a x b` on homogeneous elements, where the first factor is read in `A` under the graded-opposite equivalence. Using the formula on homogeneous pure tensors and extending by span induction proves preservation of degrees and the Leibniz rule (`tensorAction_smul_mem`, `tensorAction_leibniz`). Thus `toTensorModule` equips the same underlying graded complex with a right differential graded module structure over the tensor product.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Endomorphism/BimoduleToTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.toLeftModule_grading`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
