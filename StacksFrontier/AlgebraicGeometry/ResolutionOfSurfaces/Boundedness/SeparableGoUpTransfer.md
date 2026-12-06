# Ascending reduction to rational singularities

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.SeparableGoUpTransfer`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The final theorem, `isReductionToRationalSingularitiesPossible_of_finite_of_isSeparable` (Tag 0AXL), transfers the reduction-to-rational-singularities property from A to B for an injective finite local map of two-dimensional normal Nagata local domains whose fraction-field extension is separable. The property is the uniform length bound on first structure-sheaf cohomology across normal modifications, not a claim that B itself has rational singularities. The hypothesis that A has dimension two is not used in the proof.

The proof combines the fraction-field trace identity with uniform length bounds for the cokernels of restriction to principal zero schemes, converts those bounds to torsion bounds, and uses finite domination of normal modifications (`isDominatedByFiniteOverBase`). Two intermediate forms take inputs instead: `isReductionToRationalSingularitiesPossible_of_isSeparable` takes the domination condition (with B Nagata of dimension two), and `isReductionToRationalSingularitiesPossible_of_isDominated` takes both that condition and the zero-scheme bounds, for local normal domains with no Nagata or dimension hypothesis.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AXL](https://stacks.math.columbia.edu/tag/0AXL) | `isReductionToRationalSingularitiesPossible_of_finite_of_isSeparable` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/SeparableGoUpTransfer.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
