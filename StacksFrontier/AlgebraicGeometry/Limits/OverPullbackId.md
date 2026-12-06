# Pullback of an identity object

Module `StacksFrontier.AlgebraicGeometry.Limits.OverPullbackId`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map f : B → A of schemes, `AlgebraicGeometry.overPullbackIdIso` identifies the pullback of id_A in the over category with id_B. Pullback of an identity makes the second projection invertible. `overPullbackIdIso_inv_left_comp_fst` states that the inverse comparison followed by the first projection equals f, by the pullback equation.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/OverPullbackId.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
