# Gluing sheaves of modules along a locally directed cover

Module `StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.Descent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Gluing data of sheaves of modules on a scheme S (`ModulesGlueData`) needs transition isomorphisms between any two charts. The file builds them from comparisons given only along inclusions i ≤ j of charts, by a descent step: comparison isomorphisms given over the members of a cover and agreeing on overlaps glue to one comparison over every open.

## Main definitions and results

- `TopCat.Sheaf.LocalPresheaf.IsSheaf.glue`: the section glued from a compatible family by the sheaf condition.
- `OModuleLocalPresheaf.LocalEquiv F G ι`: for presheaves of O-modules F and G on an open U of a space with a sheaf of rings O, a family of opens covering U and, over every open V inside the k-th one, an O(V)-linear isomorphism F(V) ≅ G(V), commuting with restriction, any two agreeing where both are defined. `symm` reverses it.
- `LocalEquiv.glueLinearEquiv`: if F and G are sheaves, the glued O(V)-linear isomorphism F(V) ≅ G(V) for every open V ⊆ U; `glueLinearEquiv_eq` shows that it equals the k-th comparison inside the k-th member, and `glueLinearEquiv_map` that it commutes with restriction.
- `ModulesDirectedGlueData S f`: for a preorder ι and open immersions fᵢ : Yᵢ → S, a sheaf of modules on each Yᵢ, the condition that i ≤ j puts the image of fᵢ inside that of fⱼ (`opensRange_mono`), local directedness (`locallyDirected`: the overlap of the images of fᵢ and fⱼ is covered by the images of the f_k with k ≤ i and k ≤ j), and for i ≤ j a linear comparison of sections over opens inside the image of fᵢ, commuting with restriction and functorial in the inclusion. `locallyDirected₃` extends local directedness to three charts.
- `pairEquiv`: the comparison of charts i and j through a chart k below both; by `pairEquiv_eq_of_le` and `pairEquiv_eq_pairEquiv`, passing through a smaller chart, or through two charts with a common chart below, gives the same result.
- `pairLocalEquiv` and `pairTrans`: these comparisons form a `LocalEquiv` on the overlap of charts i and j, whose gluing is the transition isomorphism over every open in the overlap. `pairTrans_eq` identifies it with the comparison through any k below both, `pairTrans_eq_trans_symm` with the inverse of the given comparison when j ≤ i, and `pairTrans_map` and `pairTrans_pairTrans` give compatibility with restriction and the cocycle condition.
- `toModulesGlueData`: the resulting pairwise gluing datum, with the same modules (`toModulesGlueData_mod`).

## Watch for

The preorder ι need not be directed; only `opensRange_mono` and `locallyDirected` relate it to the charts. Everything, ι included, lies in one universe u. The module docstring also announces the glued module of directed data and its isomorphisms with the chart modules; the file stops at `toModulesGlueData`, to which the gluing of `ModulesGlueData` applies.

The file cites Tags 00AM and 01NQ.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/Descent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 68 declarations of the source file 62 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.ModulesDirectedGlueData.chartIso`, `Stacks.SheafOfModules.ModulesDirectedGlueData.chartSectionsIso`, `Stacks.SheafOfModules.ModulesDirectedGlueData.glued`, `Stacks.SheafOfModules.ModulesDirectedGlueData.pre_map`, `Stacks.SheafOfModules.ModulesDirectedGlueData.toModulesGlueData_trans`, `Stacks.SheafOfModules.OModuleLocalPresheaf.LocalEquiv.glueLinearEquiv_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
