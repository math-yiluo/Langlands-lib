# Standard affine cover of the relative Rees blowup

Module `StacksFrontier.AlgebraicGeometry.Blowup.Transform.StandardChart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ideal sheaf data I on a scheme X, an affine open U of X and a section a of I(U), `blowUpAffineChartRing I U a` is the affine blowup algebra Γ(X, U)[I(U)/a], the subring of the localization of Γ(X, U) away from a. `blowUpAffineChart` maps its spectrum into the blowup: it identifies the spectrum with the basic open of the degree-one Rees element of a in the Proj of the Rees algebra over U (`affineBlowupStandardOpenIso`, Tag 0804) and follows it with the relative Proj chart over U. It is an open immersion, and by `blowUpAffineChart_comp_blowUpToBase` its composite with the blowup morphism is `Spec` of the canonical map Γ(X, U) → Γ(X, U)[I(U)/a] followed by the inclusion of U.

`exists_mem_range_blowUpAffineChart_of_mem` puts every point of the blowup lying over U on one of these charts, by `blownUpAffine_chart_cover`; choosing an affine open around the image of a point gives `exists_mem_range_blowUpAffineChart`, packaged as the open cover `blowUpAffineChartCover`, indexed by pairs (U, a).

A zero section is allowed as a chart parameter but gives an empty chart (`isEmpty_spec_blowUpAffineChartRing_of_eq_zero`), since its degree-one Rees element is zero (`reesDegreeOne_zero'`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Transform/StandardChart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
