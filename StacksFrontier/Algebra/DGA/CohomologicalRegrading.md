# From homological to cohomological grading

Module `StacksFrontier.Algebra.DGA.CohomologicalRegrading`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an algebra A over a commutative ring R and submodules 𝒜 : ℕ → Submodule R A, `DividedPowers.TateResolution.cohomologicalGrade` puts the piece 𝒜 k in degree −k (`cohomologicalGrade_neg_natCast`) and the zero submodule in every positive degree. `gradeToCohomologicalGrade` is the identity on each piece read as a linear equivalence in its new degree, and `toCohomologicalGradeDirectSum` maps the direct sum by relabeling each summand. For a graded ring, `cohomologicalGradeDecompose` is the old decomposition followed by this relabeling; it is inverse to summing the components, which is checked on components (positive components vanish), and gives the instance `cohomologicalGrade.decomposition`. `cohomologicalGrade.gradedMonoid` and `cohomologicalGrade.gradedAlgebra` show that the regraded pieces of a graded monoid or graded algebra form one again: degrees add under k ↦ −k, and a product with a factor of positive degree is zero.

## Differential

If the ℕ-grading is a graded algebra and its linear differential satisfies `IsDifferentialGradedAlgebra`, `regradedDifferentialGradedAlgebra` equips the same algebra and differential with the ℤ-grading, as an object of the library's bundled `DifferentialGradedAlgebra` (ℤ-graded, differential of degree +1). The old differential lowers degree and vanishes in degree zero, so `d_mem_cohomologicalGrade` raises the new degree by one. The old Leibniz sign is unchanged because (−1)⁻ᵏ = (−1)ᵏ. The square-zero identity is inherited.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DGA/CohomologicalRegrading.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
