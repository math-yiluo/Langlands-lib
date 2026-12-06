# Shift compatibility of maps in derived tensor

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedTensorNatTransCommShift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For DG algebras A, B over a commutative ring R in one universe and a map f : N → N′ of DG (A, B)-bimodules, the transformation 1 ⊗ f commutes with every integral shift: on DG modules, in their homotopy categories, after localizing the target, and on the total left derived tensor functors. The instances are `DifferentialGraded.Bimodule.tensorModuleNatTrans_commShift`, `tensorHomotopyNatTrans_commShift`, `ordinaryTensorNatTrans_commShift` and `derivedTensorNatTrans_commShift`.

The shift comparison for the ordinary tensor functor is the inverse of the sign-free isomorphism (M ⊗_A N)[n] ≅ M[n] ⊗_A N (`commShiftIso_tensorCompFunctor_hom_app`). On a pure tensor both routes in the naturality square send x ⊗ y to x ⊗ f(y). The comparison with the quotient by homotopy commutes with shift (`tensorCompFunctor_quotient_commShift`), so shift compatibility descends along this quotient and then transfers to the induced natural transformation of left derived functors.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorNatTransCommShift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
