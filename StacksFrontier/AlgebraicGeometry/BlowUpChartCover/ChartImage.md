# The preimage of an affine blowup chart in local Proj

Module `StacksFrontier.AlgebraicGeometry.BlowUpChartCover.ChartImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `I` be ideal-sheaf data on a scheme `X`, `U` an affine open of `X` and `a ∈ I.ideal U`. `chartOpen_eq_image` states that the image `chartOpen I U a` of the standard affine chart of the blowup at `a` is the image, under the relative-`Proj` chart over `U`, of the standard open `D₊(a⁽¹⁾)` of the degree-one Rees element of `a`. `preimage_relativeProjChart_chartOpen` states that the preimage of `chartOpen I U a` under that relative-`Proj` chart is `D₊(a⁽¹⁾)`.

The first statement rewrites the range of the chart through its factorization via `D₊(a⁽¹⁾)` (`range_chart`). The second follows because the relative-`Proj` chart is an open immersion, so the preimage of the image of an open is that open.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/BlowUpChartCover/ChartImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
