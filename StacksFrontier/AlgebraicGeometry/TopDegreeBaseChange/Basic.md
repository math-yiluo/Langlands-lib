# The data of a top-degree base-change situation

Module `StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A top-degree base-change situation, the structure `TopDegreeBaseChangeSituation` (Tag 0EX3), consists of a morphism between quasi-compact quasi-separated schemes, a natural degree bound d, and the hypothesis that every quasi-coherent sheaf has zero higher direct images above d along the original morphism. A Cartesian square `IsPullback g' f' f g`, with `g : Y' ⟶ Y` and `f' : X' ⟶ Y'`, records the specified base change; higher direct images are the `ℤ`-indexed right derived functors of pushforward. This file defines the data; it does not prove that vanishing or a cohomology comparison persists in the new square.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
