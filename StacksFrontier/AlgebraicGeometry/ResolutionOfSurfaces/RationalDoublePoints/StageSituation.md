# Stalk comparisons for a blowup at a closed point

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.StageSituation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed point p of a scheme X, the inverse image of the vanishing ideal sheaf of p along `Spec 𝒪_{X,p} ⟶ X` is the maximal-ideal sheaf of the local ring (`comap_fromSpecStalk_vanishingIdeal_singleton`). The maximal-ideal sheaf also transports along `Spec` of an isomorphism of local rings (`comap_maximalIdealSheaf_specMap_ringEquiv`).

Let g : Y ⟶ X be a flat preimmersion and I an ideal sheaf on X. A closed point q of the blowup of X in I lying over g y₀ has a closed lift over y₀ to the blowup of Y in the inverse image of I, with local ring isomorphic to that at q (`exists_isClosed_ringEquiv_stalk_blowUp_comap`). The proof uses the blowup base-change square and the isomorphism on stalks of a flat preimmersion. In particular, if a local ring A is isomorphic to the local ring at a closed point p, a closed point of the blowup of X in p lying over p has the local ring of a closed point of the maximal-ideal blowup of Spec A (`exists_isClosed_ringEquiv_stalk_blowUp_maximalIdealSheaf`).

The module docstring also announces results on rational double point stages and on termination that are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/StageSituation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.PointBlowupStage.exists_next_of_chart_isRationalDoublePointAt`, `AlgebraicGeometry.PointBlowupStage.isRationalDoublePointAt_blowUp`, `AlgebraicGeometry.RationalDoublePointSituation.isRationalDoublePointAt_blowUp_of_ringEquiv`, `AlgebraicGeometry.RationalDoublePointSituation.not_forall_exists_chart`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
