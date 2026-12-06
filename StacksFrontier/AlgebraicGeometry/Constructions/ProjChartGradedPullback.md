# Pullback compatibility of morphisms defined by graded sections

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjChartGradedPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix a nonnegatively graded commutative ring, `j : T′ → T`, and graded section data `ψ` for an invertible L. Assume that the given data `ψ′` for `j^*L` have the pulled-back value of `ψ` on each homogeneous element. `nonvanishingOpen_eq` and `coveringOpen_eq` identify the nonvanishing opens and their union after pullback with the corresponding inverse images.

For a homogeneous f of positive degree, use opens `V, V′` on which the respective values of f do not vanish, with `V′ ⊆ j⁻¹V`. `lift_eq` says that the two maps from the degree-zero localization at f agree after pullback of functions. This is checked on homogeneous fractions `x/f^n` by compatibility of section ratios, including equality of the two denominators (`ratioOf_den_congr`). `resLE_toSpecAway` transports compatible ring maps to compatible morphisms by functoriality of the affine spectrum. It gives `resLE_chartToProj` for these charts, and equality on the chart cover then gives `resLE_glued` on the entire covering open. Existence of `ψ′` with the required values is assumed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjChartGradedPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
