# Forward associativity map for the relative DG tensor product

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorAssoc`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let M be a right DG A-module, N a DG (A,B)-bimodule, and N′ a DG (B,C)-bimodule over a common commutative base R, with the algebras and modules in the universe of R. With N″ = N ⊗_B N′ the composite bimodule, `DifferentialGraded.Bimodule.assocForward` is the right DG C-module map M ⊗_A N″ ⟶ (M ⊗_A N) ⊗_B N′. The theorem `assocForward_pure` computes it on all triply pure tensors as x ⊗ (y ⊗ y′) ↦ (x ⊗ y) ⊗ y′.

For homogeneous x of degree p, `assocHomLeft` is the degree-p right B-linear map y ↦ x ⊗ y. Applying the DG tensor functor with N′ and extending linearly over the grading gives `assocTotal`. The left A-action on N″ is obtained by applying that tensor functor to left multiplication on N (`compTensor_leftActionTotal_eq`), which gives the balance equation. The resulting `assocBalanced` also respects the grading and signed differential, so it lifts by the universal property. Only the forward map is constructed here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorAssoc.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
