# Identifying comparisons for pullback of tensor powers

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjChartSectionPullbackMul`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `j : Y′ → Y` and an invertible L on Y, `pullbackNatTensorPowIso_inv` identifies the inverse comparison for the natural tensor powers with the forward comparison for integer powers in degree `n ≥ 0`. The transports between the nonnegative powers are identities, so functoriality of pullback on identity maps removes them.

`pullbackNatTensorPowIso_inv_zero` specializes to degree zero, where the map from the pullback of the tensor unit to the tensor unit is `unitPullbackHom`. The multiplicativity of pulled-back sections that the module docstring announces, with its reduction to one identity of morphisms and the degree-zero and successor cases, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjChartSectionPullbackMul.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 2 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjChartSectionPullback.cancel_front`, `Stacks.AlgebraicGeometry.ProjChartSectionPullback.mulMap_comp_pullbackNatTensorPowIso_inv`, `Stacks.AlgebraicGeometry.ProjChartSectionPullback.mulMap_comp_pullbackNatTensorPowIso_inv_zero`, `Stacks.AlgebraicGeometry.ProjChartSectionPullback.mulSections_eq_globalSection_mul`, `Stacks.AlgebraicGeometry.ProjChartSectionPullback.pullSection_mulSections_of_mulMap`, `Stacks.AlgebraicGeometry.ProjChartSectionPullback.pullSection_mulSections_of_succ`, `Stacks.AlgebraicGeometry.ProjChartSectionPullback.pullSection_mulSections_zero`, `Stacks.AlgebraicGeometry.ProjChartSectionPullback.secOf_pullSection`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
