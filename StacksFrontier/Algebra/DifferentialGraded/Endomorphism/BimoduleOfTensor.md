# Recovering a DG bimodule from a right module over the tensor algebra

Module `StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleOfTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For DG algebras A and B over a commutative ring R, `DifferentialGraded.Bimodule.tensorAlgebra A B` is the graded tensor product of the graded opposite `oppAlgebra A` with B. A right DG module N over this algebra restricts to `ofTensorRightModule` over B and `ofTensorOppModule` over the graded opposite of A. The left–right equivalence gives a left A-module `ofTensorLeftModule` from the latter restriction.

`ofTensorCochainIso` identifies the underlying complex of that left module with the complex of the right B-module. It uses the counit of the left–right equivalence (`ofTensorCounitIso`) and the chain isomorphism induced by a DG module isomorphism (`DifferentialGradedModule.isoToCochainComplexIso`; `isoToLinearEquiv` gives the linear equivalence of the underlying modules). This identification transports the left action, giving `ofTensorAction`. On homogeneous a of degree m and x of degree p, `ofTensorModule_leftAction_apply` computes a·x as (−1)ᵐᵖ times the right action of the image of a ⊗ 1, with a read in the graded opposite. The proof tracks the counit through the homogeneous action formula of the left–right equivalence.

`ofTensorModule` bundles the resulting DG (A,B)-bimodule. Compatibility with the right action uses the graded commutation of the two factors of the tensor algebra, accounting for the Koszul sign on homogeneous inputs. This is the construction from a tensor-algebra module, not the equivalence in both directions.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Endomorphism/BimoduleOfTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
