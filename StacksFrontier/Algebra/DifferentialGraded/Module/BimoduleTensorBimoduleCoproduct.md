# Coproduct preservation in the DG bimodule variable

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorBimoduleCoproduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let B and C be DG algebras over a commutative ring R, everything in the universe of R, and fix a right DG B-module W. Read the varying DG (B,C)-bimodules as right DG modules over the graded tensor algebra Bᵒᵖ ⊗_R C. For a family Y of such modules indexed by a type with decidable equality, `DifferentialGraded.Bimodule.isColimit_tensorBimoduleFunctor_directSumCofan` shows that applying W ⊗_B − to the direct-sum inclusions exhibits W ⊗_B (⨁ᵢ Yᵢ) as the coproduct of W ⊗_B Yᵢ. The theorem `preservesColimit_tensorBimoduleFunctor` gives preservation of the corresponding discrete diagram; its index type lies in the carrier universe.

Given maps from each W ⊗_B Yᵢ to a target, `bimoduleDirectSumBalanced` uses the direct-sum universal property to combine the corresponding pairings. The left B-action on the sum acts componentwise on homogeneous inclusions: the Koszul sign in its tensor-algebra description is the same before and after inclusion. This supplies the balance relation along with the grading, differential and right-action compatibilities. The pairing lifts to `bimoduleTensorDirectSumDesc`. Existence and uniqueness are checked on pure tensors, using additivity in the summed variable.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorBimoduleCoproduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
