# Restriction and inverse images on section-ring charts

Module `StacksFrontier.AlgebraicGeometry.SectionRingChartOpen.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module L, a homogeneous section a of positive degree, and `V ⊆ X_a`, `chartHomOn` gives a morphism `V ⟶ Proj R` landing in `D₊(a)`, where R is the section ring. The chart ring maps commute with restriction (`map_chartRingMap`) because the equal-degree ratios do. The induced scheme maps then commute with further restriction by `homOfLE_chartHomOn`; V need not be affine.

If `a, b` have positive degrees `d, e`, respectively, `chartHomOn_preimage_projBasicOpen` identifies the inverse image of `D₊(b)` with `X_b ∩ V` as an open of V. On this chart the localization element is `b^d/a^e`; it is evaluated as the equal-degree ratio `ab^d/a^(e + 1)`. Its numerator has nonvanishing locus `X_a ∩ X_b` and its denominator is nowhere vanishing on V.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingChartOpen/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
