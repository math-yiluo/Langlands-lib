# Smoothness of the polynomial model of projective space

Module `StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, `chartHom_comp_C` factors the coefficient inclusion of a projective chart through the polynomial ring in the affine coordinates Tⱼ/Tᵢ. Because the chart map from this polynomial ring is an isomorphism and finite polynomial extensions are smooth, `smooth_coeffToAway` gives smoothness on each chart.

`smooth_projToSpecCoeff` shows that Proj R[T₀,…,Tₙ] → Spec R is smooth. The standard variable opens cover the source, and on each the structure morphism is the spectrum map of the smooth coefficient inclusion into the degree-zero localization. Smoothness is local on the source.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjPolyChart/Smooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjPolyChart.affineChartCover_openCover_f`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
