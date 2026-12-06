# Cohomology classes of a differential graded algebra

Module `StacksFrontier.Algebra.DifferentialGraded.Cohomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a differential graded algebra A over a commutative ring R, `DifferentialGradedAlgebra.Cocycle A k` is the subtype of degree-k elements killed by d. The relation `cohomologySetoid` identifies a and b when a−b = dc for some c in degree k−1; the witnesses 0, −c, and sums of witnesses give the equivalence relation. `Cohomology A k` is its quotient, and `Cohomology.mk_eq_mk_iff` gives precisely this criterion for equality. This presents the underlying type of classes; it does not identify it with the cohomology of the associated cochain complex. The module docstring says that R and the algebra live in a single universe; the definitions take the algebra in a universe of its own.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Cohomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
