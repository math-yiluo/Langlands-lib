# The canonical comparison between two models of projective space

Module `StacksFrontier.AlgebraicGeometry.ProjPolyChart.Comparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`projCompare` maps polynomial Proj over R to the base-change model of projective space over R. It is the pullback lift determined by the morphism to Spec R through the degree-zero ring and the morphism to the integral model from the canonical coefficient map. The latter map is defined everywhere since every named coordinate is preserved.

`polynomialComparisonOfIsIso` assumes that the comparison is invertible and packages its inverse as `PolynomialComparison`: the isomorphism from the base-change model to polynomial Proj, with the coordinate map and both projection compatibilities. Invertibility of `projCompare` is a hypothesis here and is not proved in this file.

Stacks Project, Tag 01NF, Tag 01MY and Tag 03GL.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjPolyChart/Comparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
