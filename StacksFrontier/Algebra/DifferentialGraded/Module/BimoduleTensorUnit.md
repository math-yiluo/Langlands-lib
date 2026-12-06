# The regular DG module as a left tensor unit

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorUnit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For DG algebras A and B over a commutative ring and a DG (A, B)-bimodule N, `DifferentialGraded.Bimodule.tensorRegularIso` identifies A ⊗_A N, the tensor product (`tensorObj'`) of the right regular module A with N over A, with the underlying right DG B-module of N. Its forward map sends a ⊗ y to a·y. The left action supplies the balanced bilinear map, and the inverse sends y to 1 ⊗ y. Unit and balance show the two identities.

`tensorShiftRegularIso` gives A[k] ⊗_A N ≅ N[k] by composing the shift comparison with the shifted unit isomorphism. On pure tensors its value is still a·y, with no sign (`tensorShiftRegularIso_hom_pure`).

In the derived category, `derivedTensorRegularIso` identifies the derived tensor of the class of A with N with the class of N. The class of the regular module is left orthogonal to acyclic objects in the homotopy category, so the comparison counit from derived tensor to the localized ordinary tensor is invertible there. Commutation of derived tensor with the integer shift gives `derivedTensorShiftRegularIso` at the shift of the class of A.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorUnit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
