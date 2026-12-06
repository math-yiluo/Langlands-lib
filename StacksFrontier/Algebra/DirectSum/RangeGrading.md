# The internal grading of a direct sum

Module `StacksFrontier.Algebra.DirectSum.RangeGrading`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a direct sum ⨁ i, V i of modules over a semiring, the range of each summand inclusion is a submodule `DirectSum.rangeGrading` of the total module (`mem_rangeGrading`). These ranges define the tautological internal grading, as the decomposition `DirectSum.rangeGradingDecomposition`. The summand inclusion is a bijection onto its range (`rangeRestrict_lof_bijective`), giving the linear equivalence `DirectSum.rangeGradingEquiv` in the reverse direction. This equivalence takes a homogeneous element to the unique summand value representing it (`rangeGradingEquiv_eq_of_coe_eq`). The file also records transport of inclusions across equal indices (`of_eq_of_heq`) and, for summands that are additive groups, compatibility with subtraction and scalar multiplication (`of_sub_smul`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DirectSum/RangeGrading.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
