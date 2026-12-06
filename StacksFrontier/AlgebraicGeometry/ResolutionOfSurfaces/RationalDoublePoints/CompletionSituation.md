# Completing a rational double point situation

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.CompletionSituation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The maximal-ideal completion of a Noetherian local ring is complete for its own maximal ideal. The construction `RationalDoublePointSituation.completion` upgrades the completion of the ring in a rational double point situation to a situation of the same kind. It uses the original situation's normality assumption on the completion, the Nagata property of the completion, invariance of dimension, and rationality of the completion from `definesRationalSingularity_adicCompletion_and_isNormalDomain_stalk_blowUp`. The Gorenstein condition comes from flatness and the Gorenstein closed fiber, which is a field, and nonregularity is preserved by the regularity comparison for completion. Completeness (`isAdicComplete_maximalIdeal_adicCompletion`, also the instance `isAdicComplete_completion`) makes the second completion isomorphic to the first, so it too is a normal domain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/CompletionSituation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
