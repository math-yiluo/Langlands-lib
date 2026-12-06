# The canonical projection formula map on ringed spaces

Module `StacksFrontier.AlgebraicGeometry.ProjectionFormulaMap.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of ringed spaces f from X to Y, an 𝒪_X-module G and an 𝒪_Y-module H, `projectionFormulaMap'` constructs the map from f_*G tensored with H to the pushforward of G tensored with f^*H. Its adjoint first applies the pullback tensor comparison and then the counit on the pullback of f_*G. The construction does not require affineness or quasi-coherence, and the file asserts nothing about invertibility.

The module docstring also announces naturality of this map in both arguments and its compatibility with the adjunction unit; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectionFormulaMap/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.ProjectionFormula.adjunctionTensorMap_homEquiv`, `Stacks.ProjectionFormula.adjunctionTensorMap_homEquiv_assoc`, `Stacks.ProjectionFormula.projectionFormulaMap'_eq`, `Stacks.ProjectionFormula.projectionFormulaMap'_natural`, `Stacks.ProjectionFormula.projectionFormulaMap'_natural_assoc`, `Stacks.ProjectionFormula.projectionFormulaMap'_unit`, `Stacks.ProjectionFormula.projectionFormulaMap'_unit_assoc`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
