# Coproduct preservation in the DG module variable

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorCoproduct`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For DG algebras A and B over a commutative ring R, with carriers and modules in the universe of R, and a fixed DG (A,B)-bimodule N, `DifferentialGraded.Bimodule.isColimit_tensorCompFunctor_directSumCofan` shows that the images of the direct-sum inclusions of a family of right DG A-modules Mᵢ, indexed by a type with decidable equality, exhibit (⨁ᵢ Mᵢ) ⊗_A N as the coproduct of Mᵢ ⊗_A N. The theorem `preservesColimit_tensorCompFunctor` states preservation of the corresponding discrete colimit; the index type is in the carrier universe.

A family of maps from the individual tensors to a target induces the balanced bilinear map `directSumBalanced` by the direct-sum universal property. Its grading, differential and balance conditions on homogeneous elements use `DifferentialGradedModule.directSumGrading_induction`, which reduces a homogeneous sum to inclusions of homogeneous terms of that same degree. The tensor universal property then produces `tensorDirectSumDesc`. Compatibility with each inclusion and uniqueness are proved on pure tensors; uniqueness also uses direct-sum induction in the first factor.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorCoproduct.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
