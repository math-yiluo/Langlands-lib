# Projective space is the projective bundle of a finite free sheaf

Module `StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.ProjectiveSpaceMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over any scheme X, the projective bundle of the free module sheaf of rank n+1 is isomorphic over X to projective n-space (Tag 01OE; `projectiveBundleIsoProjectiveSpace`). On every chart, the graded sections of the free symmetric algebra are a polynomial ring. Its homogeneous coordinates (`chartCoordHom`) induce a map to integral projective space (`chartToProjectiveSpace`), and compatibility with restrictions (`res_comp_chartCoordHom`) makes these maps a cocone on the chart system (`projectiveSpaceCocone`). This yields a morphism from the relative Proj to integral projective space (`projectiveBundleToIntegralModel`). Together with its structural projection to X it defines the morphism to projective space over X (`projectiveBundleToProjectiveSpace`).

For an open `U`, `chartIsoProjPoly` identifies the chart with the polynomial model of projective n-space over `Γ(X, U)`, and `chartCompare`, its composite with the comparison of the two models of projective space over a ring, is an isomorphism onto projective n-space over `Spec Γ(X, U)`. For `U` affine its two legs are the chart's projection to `U` and its map to the integral model, and `isPullback_chart_comparison` makes the chart the inverse image, under the assembled map, of the open piece of projective n-space over `U`. These opens cover the target, and their chart comparisons are isomorphisms, so the assembled map is an isomorphism (`isIso_projectiveBundleToProjectiveSpace`). The theorem `projectiveBundleIsoProjectiveSpace_hom_comp_fst` records its compatibility with the structural projection to X. Comparison of the two twisting sheaves is separate.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01OE](https://stacks.math.columbia.edu/tag/01OE) | `projectiveBundleIsoProjectiveSpace` |  |
| [01OE](https://stacks.math.columbia.edu/tag/01OE) | `projectiveBundleIsoProjectiveSpace_hom_comp_fst` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/ProjectiveSpaceMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 40 declarations of the source file 39 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SymGraded.chartCoordHom_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
