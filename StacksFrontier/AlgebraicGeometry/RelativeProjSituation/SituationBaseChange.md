# Scalars and degree zero in graded section rings

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSituation.SituationBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a relative Proj situation over S, `pieceNat n` is the degree-n sheaf of modules for `n ≥ 0`; it is quasi-coherent by `isQuasicoherent_pieceNat`. On an open U, the image of a scalar `r ∈ Γ(U, 𝒪_S)` under `baseHom` is the degree-zero inclusion of `r ⋅ 1` by `coe_baseHom`.

The equality `of_smul` identifies the degree-n inclusion of `r ⋅ a` with the inclusion of a multiplied on the right by the image of r. Its proof uses multiplication of homogeneous summands in degrees `(n, 0)` and the right unit identity. With scalars on the degree-zero subring given by `gradeZeroAlgebra`, the degree-zero inclusion gives the linear equivalence `gradeZeroLinearEquiv` from sections of the degree-zero sheaf to that subring: it is injective as a direct-sum inclusion and surjective onto the degree-zero summand by construction; `of_smul` and commutativity give linearity.

The module docstring, title included, announces the covering of irrelevant ideals and the degree-zero base-change square for affine opens `U ≤ V`, and Tag 01NO from the chart condition; none of these results is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSituation/SituationBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 10 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.RelativeProj.Situation.ChartsCartesian.of_isBaseChangeOnCharts`, `Stacks.RelativeProj.Situation.chartZero_isPullback`, `Stacks.RelativeProj.Situation.gradedRestrict_of`, `Stacks.RelativeProj.Situation.gradedZeroRingHom_gradeZeroLinearEquiv`, `Stacks.RelativeProj.Situation.irrelevant_le_map`, `Stacks.RelativeProj.Situation.isPullback_specMap_baseHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
