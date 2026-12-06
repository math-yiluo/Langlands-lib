# The degree-zero localization at a projective coordinate

Module `StacksFrontier.AlgebraicGeometry.SegreEmbedding.PolyChart`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a polynomial ring graded by total degree and an index i, `chartIso` identifies the degree-zero homogeneous localization at xᵢ with the polynomial ring on indices other than i. Dehomogenization (`dehom`, extended to `fromAway`) sends xᵢ to one and the other variables to their chart coordinates. Its inverse `toAway` on polynomial generators sends the coordinate indexed by k to xₖ/xᵢ.

The key homogeneous calculation uses the scaling identity: evaluating a homogeneous polynomial of degree d at variables multiplied by c gives cᵈ times the original evaluation (`eval₂_mul_left_of_isHomogeneous`). It is the special case of a weighted version, `eval₂_mul_pow_weight_of_isWeightedHomogeneous`, proved by expanding into monomials. In the ordinary localization this shows that evaluating a homogeneous numerator at ratios gives the fraction with denominator xᵢ to the numerator's degree (`val_toAway_dehom`). Since every element of the chart ring is a fraction `a / xᵢⁿ` with `a` homogeneous of degree n, this gives `toAway_fromAway`; the other composite, `fromAway_comp_toAway`, is checked on constants and chart variables. The ring `R` is commutative, the index type has decidable equality, and the total-degree grading is taken as a `GradedAlgebra` instance hypothesis. Nothing in the file is geometric: the isomorphism is not transported to `D₊(xᵢ)`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreEmbedding/PolyChart.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
