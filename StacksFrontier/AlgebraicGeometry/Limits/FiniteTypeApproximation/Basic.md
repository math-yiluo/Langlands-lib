# Data of a finite-type approximation relative to an open

Module `StacksFrontier.AlgebraicGeometry.Limits.FiniteTypeApproximation.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given a scheme S, an open U, and a cone from U to an inverse system D on a preorder, `FiniteTypeApproximation` specifies a new nonempty directed preorder and a monotone map to the old one. Its ambient system has affine transitions and stages locally of finite type and quasi-compact over the terminal scheme. It contains an open subsystem with cartesian transition squares, identified with the reindexed D. Its limiting cones at S and U respect the inclusion and the given cone to D. Cofinality of the index map is not a field of this structure.

`botDiagram` is the one-stage system at the empty open of S, and `isLimitConstConePUnit` proves the identity cone on a one-stage constant diagram is limiting, using the unique stage to define its universal lift.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/FiniteTypeApproximation/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
