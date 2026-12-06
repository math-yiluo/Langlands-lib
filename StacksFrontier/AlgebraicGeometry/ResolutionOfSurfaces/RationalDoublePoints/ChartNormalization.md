# Normalizing a case-I chart by translating its rational point

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.ChartNormalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an upper-triangular ternary quadratic over a field `k` with a nonzero coefficient and not a scalar times a linear square, `exists_chartPoint_of_not_isScalarSqLinear` takes a proper ideal `I ⊂ k[Y, Z]` whose square contains the dehomogenization. Its quotient is `k` by the colength bound, hence is the evaluation quotient of a `k`-rational point. The dehomogenization and both first partial derivatives vanish at that point: applying a derivation to an element of `I²` leaves an element vanishing at the point.

`chartTranslation` is the determinant-one change of variables moving this point to the origin in the chart. For a relation over a local ring lifting this form, `exists_quadraticRelation_vanishing_first_row` uses lifts of the point coordinates to change maximal-ideal generators. The constant and linear terms in the translated dehomogenization vanish modulo the maximal ideal; the corresponding first-row coefficients can be absorbed into the cubic side and set to zero while leaving the binary quadratic coefficients unchanged. `exists_isGoodCoordinateForm_of_dehomogenized_mem_sq` combines these facts to produce a good coordinate. The membership of the dehomogenization in `I²`, which the source derives from singularity of the blowup at the point cut out by `I`, is a hypothesis of `exists_chartPoint_of_not_isScalarSqLinear` and `exists_isGoodCoordinateForm_of_dehomogenized_mem_sq`, not a consequence.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/ChartNormalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
