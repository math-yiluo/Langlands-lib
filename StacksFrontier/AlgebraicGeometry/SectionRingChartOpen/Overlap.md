# Agreement of section-ring charts on overlaps

Module `StacksFrontier.AlgebraicGeometry.SectionRingChartOpen.Overlap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For invertible L on X, let `g, h, c` be homogeneous sections in its graded section ring with `c = gh` and `deg c = deg g + deg h`. On an open V in all three nonvanishing opens, `chartRingMap_comp_awayMap` identifies the chart ring map at c precomposed with the localization transition from g with the chart ring map at g. A homogeneous fraction at g gains the same power of h in numerator and denominator; multiplicativity of section ratios cancels that factor.

For positive degree of the factor and product, `chartHomOn_eq_awayι` expresses the factor chart morphism through the standard chart of the product by functoriality of spectra. For two positive-degree sections `a, b`, `chartHomOn_eq` uses that any open in both nonvanishing opens is in the nonvanishing open of ab, and identifies both chart morphisms with the same morphism through the product chart. Affineness of V is not required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingChartOpen/Overlap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
