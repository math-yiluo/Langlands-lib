# The Koszul sign as a scalar

Module `StacksFrontier.Algebra.DifferentialGraded.Sign`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring R and integer n, `DifferentialGraded.gradedSign R n` is (−1) raised to |n| in R. `intCast_negOnePow` identifies it with the image of the integer unit (−1)ⁿ. Casting the multiplicative law for those units gives `gradedSign_add`: the sign of m + n is the product of the signs. `gradedSign_zero` gives 1 and `gradedSign_succ` negates the sign when the degree increases by one. The ring need not be commutative.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Sign.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
