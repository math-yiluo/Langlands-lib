# Backward associativity map for the relative DG tensor product

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorAssocInverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For DG algebras A, B, C over a commutative ring R (carriers and modules in the universe of R), a right DG A-module M and DG bimodules N over (A,B) and N′ over (B,C), `DifferentialGraded.Bimodule.assocInverse` is the right DG C-module map (M ⊗_A N) ⊗_B N′ ⟶ M ⊗_A (N ⊗_B N′). The formula `assocInverse_pure` sends (x ⊗ y) ⊗ y′ to x ⊗ (y ⊗ y′).

## Construction

The inner tensor M ⊗_A N has its universal property for targets that are right DG B-modules. The right DG C-module M ⊗_A (N ⊗_B N′) is therefore not used directly as its target. Instead `assocHomPresentation` presents the internal Hom from N′ into this target as a right DG B-module. For homogeneous x and y, `assocPairHom` is the homogeneous map sending y′ to x ⊗ (y ⊗ y′). These maps extend by the decompositions of M and N to `assocInvTotal`; `assocInvBalanced` proves the grading, signed differential and action equations of the resulting pairing.

The pairing lifts to a DG B-module map `assocPsi` from M ⊗_A N. The tensor–Hom correspondence then gives the required DG C-module map. Its evaluation formula on a pure tensor w ⊗ y′ is evaluation of `assocPsi` at w against y′, and the triple-pure formula follows by decomposing the first two inputs into homogeneous parts. The inverse identities themselves are not proved in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorAssocInverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 40 declarations of the source file 39 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.compPure_d`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
