# Degree shifts for graded modules

Module `StacksFrontier.AlgebraicGeometry.GradedLocalization.ModuleMaps`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An ℕ-graded ring acts on a ℤ-graded module by shifting integer degrees. The degree action needed to express this in `SetLike.GradedSMul` is supplied by `Stacks.GradedLocalization.instVAddNatInt`, which sends n and z to the integer sum n + z.

The instance is scoped to `Stacks.GradedLocalization`. Tag 01M4 refers to the degree-zero localization and standard-open restriction maps in the imported development.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GradedLocalization/ModuleMaps.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
