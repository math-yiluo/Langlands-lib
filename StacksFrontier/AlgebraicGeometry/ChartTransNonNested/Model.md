# Gluing module charts from common local models

Module `StacksFrontier.AlgebraicGeometry.ChartTransNonNested.Model`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`ModelData X U` consists of charts (schemes with morphisms to X, each carrying a sheaf of modules), indexed like the opens Uᵢ of X, and a refinement by opens L_k such that each Uᵢ and each meet L_k ⊓ L_k' is covered by the members contained in it. Over each L_k it gives a model presheaf of 𝒪_X-modules and, for every chart with L_k ≤ Uᵢ, a local isomorphism `cmp` between the pushed-forward chart module and the model. For nested members L_k ≤ L_k' a chart-independent transition `modelTrans` between the models must commute with these identifications (`cmp_modelTrans`).

`loc` compares two charts over L_k by passing from one chart to the model and back to the other. Cancellation of the middle comparison gives the local cocycle (`loc_comp`), while `cmp_modelTrans` gives compatibility with shrinking the member (`loc_mono`). These facts supply `toRefinementData` and `toChartGlueData`, and hence a glued module sheaf `glued`. For a chart whose morphism is an open immersion with image inside Uᵢ, `chartIso` identifies the restriction of the glued sheaf along that chart with its given module.

The module docstring also lists the composite comparison of two charts over a member and its cocycle condition as main results; the file does not contain them.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChartTransNonNested/Model.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 22 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ChartTransNonNested.ModelData.toChartGlueData_trans`, `Stacks.AlgebraicGeometry.ChartTransNonNested.ModelData.trans`, `Stacks.AlgebraicGeometry.ChartTransNonNested.ModelData.trans_app_of_le`, `Stacks.AlgebraicGeometry.ChartTransNonNested.ModelData.trans_map`, `Stacks.AlgebraicGeometry.ChartTransNonNested.ModelData.trans_trans`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
