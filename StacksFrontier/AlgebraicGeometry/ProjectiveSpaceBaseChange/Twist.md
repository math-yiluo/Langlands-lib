# The twisting sheaf on integral projective space

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceBaseChange.Twist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`projectiveSpaceAtUniverseTwistingSheaf` denotes the twist of any integer degree d on the integral model of projective n-space. It uses the twisting sheaf on Proj of the polynomial ring in n+1 variables over the integers with the grading by total degree. It is an abbreviation; nothing is proved about it in the file. The module docstring announces that twisting commutes with base change and a reformulation of regularity after pullback; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceBaseChange/Twist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isMRegular_pullback_iff_forall_isZero`, `AlgebraicGeometry.isZero_Hgroup_projectiveTwist_pullback_iff`, `AlgebraicGeometry.projectiveTwistPullbackCoreIso`, `AlgebraicGeometry.projectiveTwistPullbackIso`, `AlgebraicGeometry.projectiveTwist_eq`, `AlgebraicGeometry.twistingSheafPullbackIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
