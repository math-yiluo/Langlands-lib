# Separatedness of a scheme at a stage of an inverse limit

Module `StacksFrontier.AlgebraicGeometry.Limits.Descending.Separated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let a cofiltered thin diagram of quasi-compact quasi-separated schemes have affine transitions and a separated limit. The theorem `exists_isSeparated_stage` shows that one stage is separated. It starts from a finite affine cover of one stage, then checks separatedness through the maps from chart intersections into products of pairs of charts. The corresponding maps over the limit are closed immersions. Affine descent and simultaneous choice of a common stage give the intersection tests at a single stage.

This is the existence statement in the scheme universe for a thin index category. The formulation for an essentially small directed preorder, with separatedness at all later stages, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/Descending/Separated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 21 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.eventually_isSeparated`, `AlgebraicGeometry.eventually_isSeparated_of_exists_stage`, `AlgebraicGeometry.isSeparated_of_later_of_stage_isSeparated`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
