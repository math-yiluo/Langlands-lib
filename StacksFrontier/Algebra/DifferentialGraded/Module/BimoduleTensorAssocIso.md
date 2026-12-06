# Associativity isomorphism for relative DG tensor functors

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorAssocIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For DG algebras A, B, C over a commutative ring R (carriers and modules in the universe of R), DG bimodules N over (A,B) and N′ over (B,C) and a right DG A-module M, `DifferentialGraded.Bimodule.assocIso` identifies M ⊗_A (N ⊗_B N′) with (M ⊗_A N) ⊗_B N′ as right DG C-modules. Its forward map sends x ⊗ (y ⊗ y′) to (x ⊗ y) ⊗ y′, with the reverse formula for the inverse.

The two compositions (`assocForward_assocInverse`, `assocInverse_assocForward`) fix triple pure tensors. Extensionality for linear maps on the inner tensor products reduces arbitrary inner inputs to pure tensors, and tensor-map extensionality then gives both identities. For a DG module map f : M ⟶ M₂, the two sides of `assocForward_naturality` both send triple pure tensors to (f(x) ⊗ y) ⊗ y′. Thus `tensorCompFunctorAssocIso` is a natural isomorphism from tensoring with N ⊗_B N′ to tensoring with N followed by tensoring with N′, as functors from right DG A-modules to right DG C-modules.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorAssocIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
