# Degreewise equivalences of graded rings

Module `StacksFrontier.Algebra.DirectSum.GradedRingEquiv`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For two families A i, B i of additive commutative monoids, a family of additive equivalences e i : A i ≃+ B i induces an additive equivalence `DirectSum.gradedCongr e` : (⨁ i, A i) ≃+ ⨁ i, B i. The map acts on each summand by its given equivalence (`gradedCongr_of`), and the inverse applies the degreewise inverses.

If A and B carry graded multiplications (`GNonUnitalNonAssocSemiring`) and the degreewise equivalences respect them, e (i + j) (x y) = e i x · e j y, the assembled map is multiplicative (`gradedCongr_mul_of_gMul`); for graded semirings `DirectSum.gradedCongrRingEquiv` makes it a ring equivalence. Multiplicativity is checked on homogeneous summands by the direct sum multiplication formula and extended in both variables by addition. The construction needs no auxiliary common scalar ring.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DirectSum/GradedRingEquiv.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
