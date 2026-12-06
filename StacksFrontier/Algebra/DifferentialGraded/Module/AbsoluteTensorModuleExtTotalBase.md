# Extension of scalars on a tensor complex over the degree-zero base

Module `StacksFrontier.Algebra.DifferentialGraded.Module.AbsoluteTensorModuleExtTotalBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : R → A be a map of commutative rings and N a right DG module over the DG algebra given by placing A in degree zero. `DifferentialGraded.absExtTensorRightTotalNatIso` identifies the functor taking a complex K to the component complex of (⊕ₚ Kᵖ) ⊗_R N with the functor K ↦ (A ⊗_R K) ⊗_A N^•, with the signed total tensor differential. The direct sum of the pieces of K is regarded as a DG module over R in degree zero; N^• is the component complex of N.

The isomorphism precomposes the DG-module comparison with `degreeZeroTotalFunctor R R` and uses `degreeZeroTotalForgetSelfIso` to recover K as a complex. The map f supplies the algebra structure; this is an isomorphism of functors on complexes, not yet a derived tensor statement. The rings R and A and all modules lie in a single universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/AbsoluteTensorModuleExtTotalBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
