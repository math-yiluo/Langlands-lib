# Fiber dimension in a rational singularity situation

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.FibreDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`topologicalKrullDim_fiber_le_one`: if `S` is a rational surface singularity situation, every fibre of its modification `S.f` has topological Krull dimension at most one. `toVanishingSituation` reads `S` as a vanishing situation, and `toTwoModifications` views the given modification as a pair of modifications whose comparison map is the identity; the proof applies the dimension bound for the fibres of the second modification of such a pair. `topologicalKrullDim_fiber_le_natCast_one` states the same bound with `1` written as the cast of `(1 : ℕ)`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/FibreDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
