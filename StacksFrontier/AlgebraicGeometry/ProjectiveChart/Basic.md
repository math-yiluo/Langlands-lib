# Coordinate rings and the standard cover of projective space

Module `StacksFrontier.AlgebraicGeometry.ProjectiveChart.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the graded polynomial ring in n+1 variables over R, the variables have degree one and `degreeZeroEquiv` identifies its degree-zero part with R. The chart ring `ChartRing` at Tᵢ is the degree-zero localization there. `ratio` gives Tₖ/Tᵢ in this ring, with the i-th ratio equal to one. `chartHom` maps the polynomial ring over the degree-zero part in the other coordinates to the chart ring by these ratios.

`chartHom_surjective` shows that these ratios generate the chart: a homogeneous numerator of the required degree divided by a power of Tᵢ is a polynomial in the ratios, by expanding in monomials. The standard opens of the variables cover Proj by `iSup_basicOpen_X_eq_top` (the covering assertion of Tag 01NG). The module docstring also announces injectivity of the chart homomorphism, the identification of each standard open with affine n-space, and the domain, Noetherian and unique factorization properties of the chart ring; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01NG](https://stacks.math.columbia.edu/tag/01NG) | `iSup_basicOpen_X_eq_top` | standard-open covering |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveChart/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 10 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
