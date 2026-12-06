# Comparing chart maps over nested affine opens

Module `StacksFrontier.AlgebraicGeometry.Blowup.TwistOneChartCompare`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On the blowup X' of a scheme X along a quasi-coherent ideal sheaf ℐ, a section `a ∈ ℐ(U)` over an affine open U gives a standard chart and, over each open V of it, a comparison `chartEquiv` of the twist `𝒪_{X'}(1)` with the exceptional ideal sheaf: coefficient against the trivializing section times the generator `chartGeneratorRes`. This file shows, in the two cases below, that two such comparisons agree on an open V lying in both charts. Two comparisons agree as soon as their coefficient-times-generator products do.

Same base open. `app_relativeProjChart_chartGeneratorRes` reads the generator on the relative-`Proj` chart over U as the pullback of `a`. With this, `chartEquiv_agree_of_eq_base` reduces agreement for two sections `a`, `a'` over U to the identity inside the single `Proj` over U, which is `twistOneCoeff_mul_chartBaseSectionRes_comm`.

Nested base opens. For `U' ≤ U`, `restrictIdeal` restricts `a` to U', and `chartOpen_restrictIdeal_eq` identifies the chart at the restricted section with the intersection of the chart at `a` and the image of the relative-`Proj` chart over U'. `Stacks.RelativeProj.Situation.app_relativeProjChart_of_le` shows that the chart over the smaller open reads a section as the chart over the larger one does, followed by the Tag 01NO chart transition `projInclusionMap`. On an open lying in both charts, the generators agree (`chartGeneratorRes_eq_of_le`), because restricting a base section and then pulling it back equals pulling back and then restricting. The twisting coefficients agree too (`chartTwistCoeff_eq_of_le`), by transporting the trivializing coefficient along the chart transition with `app_trivializingEquiv_symm`. Multiplying coefficient by generator gives `chartEquiv_agree_of_le`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/TwistOneChartCompare.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.chartOpen_restrictIdeal_le`, `AlgebraicGeometry.mem_chartOpen_restrictIdeal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
