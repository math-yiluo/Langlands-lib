# Converting chart module sheaves into gluing data

Module `StacksFrontier.AlgebraicGeometry.SchemeModuleGlue.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`TopCat.Sheaf.OModuleLocalPresheaf.ofPresheafOfModules` reads a presheaf of 𝒪-modules on a space as chart-local data on the opens contained in a given open U, and `TopCat.Sheaf.isSheaf_ofPresheafOfModules` shows that a sheaf of 𝒪-modules so read satisfies the local sheaf condition, with no hypothesis on U.

For a morphism of schemes f : Y → X, a module sheaf M on Y and an open U of X, `chartLocalPresheaf` is the direct image of M read in this way: its sections over V ≤ U are those of M over f⁻¹(V), with scalars restricted by the section-ring map from O_X(V). It satisfies the local sheaf condition (`isSheaf_chartLocalPresheaf`). No open immersion hypothesis is needed.

Given a gluing datum of such chart-local data, `gluedModules` regards its glued presheaf of modules and sheaf proof as an object of `X.Modules`. The module docstring also announces that the sections of the glued module over an open of a chart are those of the chart's module; that identification is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 3.1.5 | `OModuleLocalPresheaf.ofPresheafOfModules` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SchemeModuleGlue/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.SchemeModuleGlue.chartLocalPresheaf_obj`, `Stacks.AlgebraicGeometry.SchemeModuleGlue.chartSectionsLinearEquiv`, `Stacks.AlgebraicGeometry.SchemeModuleGlue.gluedModules_val`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
