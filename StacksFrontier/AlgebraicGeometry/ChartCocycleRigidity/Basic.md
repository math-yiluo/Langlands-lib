# Composition of homogeneous restrictions

Module `StacksFrontier.AlgebraicGeometry.ChartCocycleRigidity.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of graded algebras `A` on a scheme and opens `W ⊆ W′ ⊆ U`, `Stacks.AlgebraicGeometry.ChartCocycleRigidity.res_res_subtype` says that restricting a homogeneous element of degree `k` from `U` through `W′` to `W` is the same as restricting it directly. The proof compares the underlying ring sections, where it is the composition law for restriction. No affineness is required.

The module docstring also announces the endomorphism family of the twists on the chart of `W` obtained by cancelling the outer comparison against the two inner ones, the per-inclusion assertions that a comparison is multiplicative and fixes restricted homogeneous global sections, and the reduction of the chart cocycle to that family being the identity; those are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChartCocycleRigidity/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ChartCocycleRigidity.IsLegDegreeSection`, `Stacks.AlgebraicGeometry.ChartCocycleRigidity.IsLegMultiplicative`, `Stacks.AlgebraicGeometry.ChartCocycleRigidity.chainIncl`, `Stacks.AlgebraicGeometry.ChartCocycleRigidity.cocycleEndo`, `Stacks.AlgebraicGeometry.ChartCocycleRigidity.cocycleEndo_eq`, `Stacks.AlgebraicGeometry.ChartCocycleRigidity.isChartCocycle_of_cocycleEndo_eq_id`, `Stacks.AlgebraicGeometry.ChartCocycleRigidity.isNestedCocycle_of_cocycleEndo_eq_id`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
