# The opposite differential graded algebra

Module `StacksFrontier.Algebra.DifferentialGraded.Opposite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring R, `DifferentialGradedAlgebra.Opposite` packages a DG algebra with an R-linear identification of its underlying module with A that preserves and reflects degrees and preserves the unit and differential. The construction `DifferentialGradedAlgebra.opposite` uses the signed reversed multiplication a ⋆ b = (−1)ⁿᵐba for homogeneous a and b of degrees n and m. It extends this formula bilinearly across the graded decomposition. The equality of signs for n m + (n+m)k and m k + n(m+k) gives associativity on homogeneous triples, and the Leibniz rule follows from that of A with the same differential. This is the graded opposite, not ordinary reversal of multiplication. `opposite` is chosen by `Classical.choice` from the existence of such data, so it is known only through the fields of `Opposite` (`mem_grading_iff`, `map_d`, `map_one`, `map_mul_of_mem`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09JG](https://stacks.math.columbia.edu/tag/09JG) | `opposite` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Opposite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
