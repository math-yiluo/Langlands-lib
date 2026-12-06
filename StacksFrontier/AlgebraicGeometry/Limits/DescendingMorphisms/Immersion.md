# A quasi-compact open inside a neighbourhood of an image

Module `StacksFrontier.AlgebraicGeometry.Limits.DescendingMorphisms.Immersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If a morphism f has quasi-compact source and its image lies in an open W of the target, `exists_compactOpen_covering_range` gives a quasi-compact open U with image contained in U ⊆ W. The image is compact, so finitely many affine opens contained in W cover it; their union is U. The descent of immersions to a stage of a cofiltered limit, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Immersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.closedImmersion_baseChange_of_open_factor`, `AlgebraicGeometry.closedImmersion_resLE_of_preimage_top`, `AlgebraicGeometry.exists_compactOpen_closed_factor`, `AlgebraicGeometry.exists_isImmersion_baseChange_of_isLimit`, `AlgebraicGeometry.exists_isImmersion_of_cartesian`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
