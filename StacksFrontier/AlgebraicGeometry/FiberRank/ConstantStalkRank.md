# Constant fibre rank globally

Module `StacksFrontier.AlgebraicGeometry.FiberRank.ConstantStalkRank`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If a module F is finite locally free and has fibre rank r at every point, `isFiniteLocallyFreeOfRank_of_forall_fiberRank_eq` gives finite local freeness of rank r on the whole scheme. It applies the imported `isFiniteLocallyFreeOfRank_restrict_of_fiberRank_eq` to the top open and descends along that one-open covering. Constancy of fibre rank is used in addition to, not instead of, finite local freeness.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiberRank/ConstantStalkRank.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
