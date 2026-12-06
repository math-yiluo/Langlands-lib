# The projection-formula map of an adjunction

Module `StacksFrontier.CategoryTheory.Adjunction.ProjectionFormulaMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given L ⊣ R, bifunctors A and B on the two categories, and a comparison from L applied to A to B applied after L on both variables, `adjunctionTensorMap` is a map A(RG,H) → R(B(G,LH)). Its adjunct is the comparison at (RG,H) followed by the counit in the first variable (`map_adjunctionTensorMap_comp_counit`).

The file also expresses it using the unit (`adjunctionTensorMap_eq_unit_comp`) and proves naturality in both variables (`adjunctionTensorMap_natural`). Applying it after the unit in the first variable is the transpose of the original bifunctor comparison (`adjunctionTensorMap_unit`), by the triangle identity. Taking A and B to be tensor products recovers the form of a projection-formula map; the categorical construction does not assert that it is invertible. The module docstring also lists lemmas splitting a bifunctor applied to a composite, and a source comment says they come from the imported `StacksFrontier.CategoryTheory.BifunctorProdMap`; neither file holds them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Adjunction/ProjectionFormulaMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
