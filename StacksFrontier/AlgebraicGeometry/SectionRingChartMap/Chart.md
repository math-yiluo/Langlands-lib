# The ring map of a section-ring chart

Module `StacksFrontier.AlgebraicGeometry.SectionRingChartMap.Chart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let L be invertible, `R = ⨁_{n ≥ 0} Γ(X, L^{⊗n})`, `a ∈ R_d`, and `V ⊆ X_a`. The map `chartRingMap` sends a degree-zero homogeneous fraction `x/a^n` to its value in `Γ(V, 𝒪_X)`, as expressed by `chartRingMap_mk`. The family `chartFamily` uses the equivalent ratio `ax/a^(n + 1)` so that the divisor exponent is positive even for `n = 0`. Compatibility with multiplying by powers of a, preservation of the unit, and multiplicativity let the family descend to the homogeneous localization.

For `d > 0`, `chartHomSubtype` and `chartHom` give the morphism `X_a ⟶ Proj R` with image in the basic open `D₊(a)`, using the affine chart correspondence. The positivity assumption is on this map to Proj; there is no assertion here that the ring map is an isomorphism.

The module docstring also announces a separate lemma that `chartHom` lands in `D₊(a)` and the statement that the chart morphism induces the chart ring map; neither is in the file, though `chartHomSubtype` carries the first.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingChartMap/Chart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 11 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SectionRingChartMap.chartHomEquiv_chartHom`, `Stacks.SectionRingChartMap.chartHom_preimage_basicOpen`, `Stacks.SectionRingChartMap.chartRingMap_mk_eq_numMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
