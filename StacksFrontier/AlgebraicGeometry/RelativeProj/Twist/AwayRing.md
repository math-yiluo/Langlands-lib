# Clearing denominators in a degreewise localization

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Twist.AwayRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded ring map with `IsAwayDegreewise` data at g, `exists_pow_mul_eq_map` proves that any target element, not necessarily homogeneous, lifts after multiplication by a sufficiently large power of the image of g. Similarly `exists_pow_mul_eq_zero` shows that any element of the kernel is killed by a power of g. The finitely many homogeneous components each have a suitable exponent, and a shared bound works for their sum. The module docstring announces that the target ring is the localization of the source away from g; that statement is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/AwayRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.GradedLocalization.IsAwayDegreewise.isLocalization_away`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
