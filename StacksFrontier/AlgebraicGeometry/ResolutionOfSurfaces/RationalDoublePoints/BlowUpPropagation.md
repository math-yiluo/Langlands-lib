# A rational double point situation on a blowup stalk

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.BlowUpPropagation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a `RationalDoublePointSituation` with ring `A`, blow up its maximal ideal. At a closed point `x`, `isNormalDomain_adicCompletion_stalk_blowUp_of_isClosed` gives that the completed stalk is a normal domain (clause (2) of Tag 0BG7). `isGorensteinLocalRing_stalk_blowUp_of_spanFinrank` uses that the stalk is two-dimensional with completion a normal domain, and that its maximal ideal needs at most three generators, to obtain Gorensteinness.

`blowUpSituationOfSpanFinrank` assembles a new situation at that stalk if it defines a rational singularity and is not regular, with the same bound on generators; `blowUpSituationOfSpanFinrank_A` records that its ring is the stalk. It combines normality, Nagata and dimension properties of the stalk with the completion and Gorenstein assertions. Rationality and nonregularity of the new stalk are inputs, not consequences asserted by this construction. The module docstring also announces that such a point is again a rational double point, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/BlowUpPropagation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RationalDoublePointSituation.isRationalDoublePointAt_blowUp_of_spanFinrank`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
