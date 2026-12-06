# Stalks of the blowup in a rational double point situation

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.BlowUpSituation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`vanishingIdeal_closedPoint_eq_maximalIdealSheaf` identifies the ideal sheaf of the closed point in the spectrum of a local ring with that attached to its maximal ideal. In a `RationalDoublePointSituation` with ring `A`, `isNormal_blowUp` applies the normality theorem for blowing up a rational surface singularity. `isNormalDomain_stalk_blowUp` and `isNagataRing_stalk_blowUp` give normal domains and Nagata rings at all points of this blowup. `ringKrullDim_stalk_blowUp_eq_two` gives dimension two at a closed point, using the dimension result for the modification of the two-dimensional base. The module docstring also announces the Situation 0BGC at a closed point of the blowup and the rational double point property there, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/BlowUpSituation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 5 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RationalDoublePointSituation.blowUpSituation`, `AlgebraicGeometry.RationalDoublePointSituation.blowUpSituation_A`, `AlgebraicGeometry.RationalDoublePointSituation.centre_initialStage`, `AlgebraicGeometry.RationalDoublePointSituation.isNormalDomain_adicCompletion_stalk_blowUp`, `AlgebraicGeometry.RationalDoublePointSituation.isRationalDoublePointAt_blowUp`, `AlgebraicGeometry.RationalDoublePointSituation.isRationalDoublePointAt_blowUp_initialStage`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
