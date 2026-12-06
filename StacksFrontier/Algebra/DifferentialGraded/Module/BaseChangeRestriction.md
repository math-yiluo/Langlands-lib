# Restriction of differential graded modules, shifts, and base-change summands

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BaseChangeRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map `φ : A → B` of differential graded algebras over a commutative ring, `DifferentialGradedModule.restrictScalarsGradedHom` restricts a graded homomorphism along `φ`. The theorem `restrictScalarsHom_isAdmissibleShortExact` restricts the graded splittings of an admissible short exact sequence, preserving admissibility. The comparisons `restrictScalarsDirectSumObjIso` and `restrictScalarsShiftIso` identify restriction of direct sums and shifts with the corresponding constructions on the restrictions, using the same underlying linear maps. Direct sums here use index types in the common universe with decidable equality; `directSumObjMapIso` assembles component isomorphisms.

For the restriction along `B → Aᵒᵖ ⊗_R B`, with A and B having carriers in the universe of R, `DifferentialGraded.Bimodule.oppTensorEquiv` identifies the underlying linear carrier with that of `A ⊗_R B`. Its formula on pure tensors is induced by the linear equivalence from the graded opposite of `A` to `A`. It preserves degrees and differentials and intertwines multiplication by the right inclusion of `B`. This yields `baseChangeRegularIso` from the restricted regular module to `(A ⊗_R B)_B`; `baseChangeDirectSumShiftsIso` assembles the same identification for a sum of shifts. The isomorphism `ofTensorRightModuleToTensorIso` recovers the right `B`-module of a bimodule by restricting its associated tensor-product module.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BaseChangeRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
