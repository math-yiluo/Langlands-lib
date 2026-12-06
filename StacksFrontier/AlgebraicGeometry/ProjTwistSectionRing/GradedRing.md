# Pointwise addition of twisted sections

Module `StacksFrontier.AlgebraicGeometry.ProjTwistSectionRing.GradedRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ℕ-graded ring S and n ∈ ℕ, the `simp` lemma `Stacks.AlgebraicGeometry.ProjTwistSectionRing.add_apply` says that the value at a point of the sum of two global sections of 𝒪_{Proj S}(n) is the sum of their values. The `simp` lemma `zero_apply` says the zero section has value zero everywhere. Both hold by `rfl`.

The module docstring announces a graded commutative ring structure on the global sections of the twists, with its bilinearity and monoid laws; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistSectionRing/GradedRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 2 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjTwistSectionRing.add_mul_left`, `Stacks.AlgebraicGeometry.ProjTwistSectionRing.cast_apply`, `Stacks.AlgebraicGeometry.ProjTwistSectionRing.cast_mul_assoc`, `Stacks.AlgebraicGeometry.ProjTwistSectionRing.cast_mul_comm`, `Stacks.AlgebraicGeometry.ProjTwistSectionRing.cast_mul_one`, `Stacks.AlgebraicGeometry.ProjTwistSectionRing.cast_one_mul`, `Stacks.AlgebraicGeometry.ProjTwistSectionRing.gradedRing`, `Stacks.AlgebraicGeometry.ProjTwistSectionRing.mul_add_right`, `Stacks.AlgebraicGeometry.ProjTwistSectionRing.mul_zero_right`, `Stacks.AlgebraicGeometry.ProjTwistSectionRing.zero_mul_left`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
