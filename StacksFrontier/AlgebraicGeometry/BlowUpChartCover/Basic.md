# The standard affine charts cover the blowup

Module `StacksFrontier.AlgebraicGeometry.BlowUpChartCover.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be ideal-sheaf data on a scheme `X`, `U` an affine open and `a ∈ I.ideal U`. `chartRing I U a` is the affine blowup algebra `Γ(X, U)[I/a]`, formed inside the localization away from `a`. `chart I U a : Spec Γ(X, U)[I/a] ⟶ Bl_I(X)` is the identification with the standard open `D₊(a⁽¹⁾)` of the local Rees projective spectrum, followed by the inclusion of that open into the blowup through the relative-`Proj` chart over `U`. It is an open immersion (`isOpenImmersion_chart`), and `chart_blowUpToBase` states that its composite with the blowup morphism is `Spec` of the canonical map `Γ(X, U) ⟶ Γ(X, U)[I/a]` followed by the inclusion of `U`. `range_chart` identifies its image with the image of `D₊(a⁽¹⁾)`.

Every point of the blowup lies in one of these charts (`iUnion_range_chart_eq_univ`): its image in `X` has an affine neighbourhood `U`, and the library's covering of the inverse image of `U` by the standard opens (Tag 0804, `AlgebraicGeometry.blownUpAffine_chart_cover`) applies. `iSup_opensRange_chart_eq_top` is the same cover as a supremum of open ranges.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/BlowUpChartCover/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
