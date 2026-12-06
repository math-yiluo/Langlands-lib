# Transporting a good diagram along a closed immersion

Module `StacksFrontier.AlgebraicGeometry.Limits.GoodDiagramClosedImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a `LimitNoetherianSituation` indexed by a nonempty directed preorder, suppose `X ↪ Z` is a closed immersion over the limit scheme S and `Z → S` has a good diagram. `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.ofIsClosedImmersion` puts X in a good diagram with the same index, model and model map, replacing the map to the model by its composite with `X ↪ Z`. The corresponding projection lemmas are `ofIsClosedImmersion_index`, `ofIsClosedImmersion_W`, `ofIsClosedImmersion_modelMap` and `ofIsClosedImmersion_toModel`.

The projections characterize the new induced map to the base change of the model as the composite of the two closed immersions, so it is itself a closed immersion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/GoodDiagramClosedImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
