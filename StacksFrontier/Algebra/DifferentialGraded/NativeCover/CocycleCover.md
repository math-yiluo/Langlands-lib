# A dg cover surjective on homogeneous cocycles

Module `StacksFrontier.Algebra.DifferentialGraded.NativeCover.CocycleCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a DG algebra over a commutative ring R and M a right differential graded A-module, in the presentation with explicit carrier and grading parameters; R, A and M may lie in different universes. The cover `CocycleCover.coverHom` indexes its summands by the homogeneous cocycles of M. For a cocycle c of degree k, the map from A[−k] sends its degree-k generator 1 to c and sends a general algebra element a to c · a. The fact that c is closed gives the chain-map equation. In that summand the generator is itself closed, so the cover is surjective on homogeneous cocycles in every degree (`coverHom_gradedSurjectiveOnCocycles`); `DifferentialGraded.NativeCover.exists_cocycle_cover` states this for a direct sum of shifts whose carrier lies in the maximum of the universes of A and M. General surjectivity of the cover is not asserted.

The file also constructs a binary product of differential graded modules with componentwise action, grading and differential (`ProdDG.prodDG`, with `ProdDG.prodHom` on maps). `isDirectSumOfShifts_prodDG` shows that a binary product of two modules isomorphic to direct sums of shifts again has that form. The indexing set is the disjoint union of the old index sets: splitting a finitely supported family along that union gives a pair of such families, and assembling the two gives the inverse.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/NativeCover/CocycleCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 37 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGraded.NativeCover.SumDS.equiv_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
