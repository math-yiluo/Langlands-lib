# Computing the degree of a finite normalization over a resolution

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.CompleteCaseStepDegree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let B → A be an injective map of domains, Y an integral scheme and g : Y → Spec B birational (only this is assumed of g). In the complete-case normalization construction, the morphism from the normalization X to Y is dominant (`isDominant_toResolution`). The maps X → Spec A and Y → Spec B are birational, so the function field degree of X over Y agrees with the degree of the fraction field of A over that of B (`finrank_functionField_toResolution`), which is the rank of A over B (`finrank_functionField_baseMap`).

For a dominant map of integral schemes, ranks of section rings over nonempty affine opens can be computed in their fraction fields (`finrank_appLE_eq_finrank_functionField`). Applied to a nonempty affine open of Y and its nonempty affine inverse image in X, this identifies the rank of the latter section ring over the former with the rank of A over B (`finrank_appLE_toResolution`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/CompleteCaseStepDegree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
