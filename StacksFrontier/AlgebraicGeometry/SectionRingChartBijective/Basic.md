# Degree-zero localization of an ample section ring

Module `StacksFrontier.AlgebraicGeometry.SectionRingChartBijective.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For L ample and invertible on X and a a section in positive degree d of its section ring, `chartRingMap_bijective` identifies the degree-zero part of localization at a with the ring of functions on `X_a`.

For injectivity, `exists_shift_numerator` expresses az in degree `d(n + 1)` when z has degree nd. If the chart numerator gives zero, the shifted section restricts to zero on `X_a`; the annihilation lemma supplies a power of a killing it, and `exists_pow_mul_of_chartFamily_eq_zero` absorbs the shift to kill z. For surjectivity, `exists_chartFamily_eq` writes any function on `X_a` as a ratio by a positive iterated power of a, then combines the exponents and removes the numerator shift. The resulting numerator conditions give bijectivity of the homogeneous localization lift. The statement does not require `X_a` to be affine.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingChartBijective/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
