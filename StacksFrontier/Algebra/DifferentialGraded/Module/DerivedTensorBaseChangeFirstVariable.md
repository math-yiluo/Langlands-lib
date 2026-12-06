# Derived tensor comparison in the first variable

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorBaseChangeFirstVariable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B, C be differential graded algebras over a commutative ring and fix a differential graded (B, C)-bimodule. Assume its derived-to-ordinary tensor comparison (the counit `derivedTensorFunctorCounit`) is invertible at the right B-module A ⊗ᵣ B. Then it is invertible at the restriction to B of any right module with a property-(P) filtration over the tensor algebra of the opposite of A with B. The theorem `DifferentialGraded.Bimodule.isIso_derivedTensorFunctorCounit_app_restrictScalars_of_propertyP` proves this; `isIso_derivedTensorFunctorCounit_app_rightModule_of_propertyP` gives the consequence for an (A, B)-bimodule with property (P), read as a right B-module.

After restriction the graded pieces are direct sums of shifts of A ⊗ᵣ B. Invertibility of the comparison is preserved under these operations and passes through the admissible short exact sequences of the filtration. This is the first-variable induction in the composition comparison of Tag 0BZ5, not the comparison for arbitrary bimodules without the starting hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorBaseChangeFirstVariable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
