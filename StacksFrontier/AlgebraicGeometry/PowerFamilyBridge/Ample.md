# Comparing the tensor powers used to test ampleness

Module `StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L on a scheme X, `tensorPowerModuleIso` compares `Stacks.AmpleProjectiveImmersion.tensorPowerModule` with `Stacks.Ample.tensorPowModule` in every integer degree. It specializes the site-level comparison of tensor powers.

`isAmpleForPowers_tensorPowerModule_iff` identifies ampleness tested with the first family with `Stacks.Ample.IsAmple`. The proof applies `Stacks.RelativeVeryAmple.isAmpleForPowers_congr_nat` to the comparisons in nonnegative degrees. This concerns the family of powers in the ampleness predicate (Tag 01PS). The module docstring also announces the comparison of the two ampleness predicates and the two forms of Tag 01VS on projective immersions, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PowerFamilyBridge/Ample.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 2 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.PowerFamilyBridge.eventualImmersionTwist_congr`, `Stacks.PowerFamilyBridge.exists_immersion_tensorPowModule_of_isAmple`, `Stacks.PowerFamilyBridge.exists_immersion_tensorPowerModule_of_isAmple`, `Stacks.PowerFamilyBridge.hasImmersionTwist_congr`, `Stacks.PowerFamilyBridge.immersionTwistGap_iff`, `Stacks.PowerFamilyBridge.invertibleTensorPowerModuleIso`, `Stacks.PowerFamilyBridge.isAmple_of_modulesIsAmple`, `Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple`, `Stacks.PowerFamilyBridge.modulesIsAmple_of_isAmple`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
