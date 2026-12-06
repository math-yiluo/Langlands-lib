# Gluing sheaves of modules along an open cover

Module `StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of rings on a topological space X and Uᵢ (i ∈ ι) opens of X. The file glues sheaves of O|_{Uᵢ}-modules along compatible O-linear isomorphisms on overlaps (the O-module case of Tag 00AM), and restates this for modules on a scheme glued along open immersions.

## Main definitions and results

- `OModuleLocalPresheaf O U`: a presheaf of O|_U-modules given on the opens V ⊆ U of X, with restriction maps semilinear over restriction of functions; `ofSheafOfModules N U` reads a sheaf of O-modules on X in this form, a sheaf by `isSheaf_ofSheafOfModules`.
- `OModuleGlueData O U`: sheaves of modules in this form on the Uᵢ and, for every open V ⊆ Uᵢ ∩ Uⱼ, an O(V)-linear isomorphism φᵢⱼ of sections over V, commuting with restriction and satisfying φⱼₖ ∘ φᵢⱼ = φᵢₖ. `toGlueData` forgets to sheaves of sets; `ofModules` builds a datum from sheaves of O-modules on X.
- `sectionsSubmodule D W`: the families of sections over the W ∩ Uᵢ matching under the φᵢⱼ, an O(W)-submodule of their product. They form `gluedPresheafOfModules`, whose underlying presheaf of sets is the one glued from `toGlueData` (`gluedPresheafOfModules_forget`), so `gluedPresheafOfModules_isSheaf` follows from the case of sets. `glued` is the resulting sheaf of O-modules.
- `chartLinearEquiv` (with `chartIso` as an isomorphism in `ModuleCat`): for V ⊆ Uᵢ, the O(V)-linear isomorphism between the glued sections over V and the sections of the i-th sheaf, taking the i-th component. It commutes with restriction (`chartLinearEquiv_restrict`), and φᵢⱼ composed with it over Uᵢ is the one over Uⱼ (`trans_chartLinearEquiv`).
- `ModulesGlueData S f`: for a scheme S and open immersions fᵢ : Yᵢ → S, a sheaf of modules on each Yᵢ and linear transition isomorphisms between the sections of the pushforwards over opens contained in two images (`openSections`), with the same conditions. `toOModuleGlueData` gives gluing data for the opens fᵢ(Yᵢ), and `glued` the glued object of `S.Modules`.
- `ModulesGlueData.chartIso`: the restriction of the glued module along fᵢ is isomorphic to the i-th module. `chartSectionsIso` is the same on sections over opens inside fᵢ(Yᵢ), and `chartSectionsIso_restrict` and `trans_chartSectionsIso` are the two compatibilities above in that form.

## Watch for

The Uᵢ need not cover X. The O(W)-module structure on the product of local sections is only a local instance, so statements about `sectionsSubmodule` do not elaborate outside the file; `chartIso`, `chartSectionsIso` and their lemmas avoid it. Everything lies in one universe u, including ι. The module docstring cites a lemma on the underlying sets of glued sections that the file does not contain; `gluedPresheafOfModules_forget` states it for presheaves.

The module docstring also cites Tag 00AL.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00AM](https://stacks.math.columbia.edu/tag/00AM) | `gluedPresheafOfModules_forget` | sheaves of O-modules, the underlying presheaf of sets |
| [00AM](https://stacks.math.columbia.edu/tag/00AM) | `gluedPresheafOfModules_isSheaf` | sheaves of O-modules, the sheaf condition |
| [00AM](https://stacks.math.columbia.edu/tag/00AM) | `glued` | sheaves of O-modules, the glued sheaf |
| [00AM](https://stacks.math.columbia.edu/tag/00AM) | `chartLinearEquiv_restrict` | sheaves of O-modules, the comparison isomorphisms |
| [00AM](https://stacks.math.columbia.edu/tag/00AM) | `trans_chartLinearEquiv` | sheaves of O-modules, compatibility of the comparisons |
| [00AM](https://stacks.math.columbia.edu/tag/00AM) | `glued` | sheaves of O-modules on a scheme, the glued module |
| [00AM](https://stacks.math.columbia.edu/tag/00AM) | `chartIso` | sheaves of O-modules on a scheme, the comparison isomorphisms |
| [00AM](https://stacks.math.columbia.edu/tag/00AM) | `trans_chartSectionsIso` | sheaves of O-modules on a scheme, the comparisons related by the transitions |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 3.3.1 | `ModulesGlueData` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 67 declarations of the source file 59 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.OModuleGlueData.chartIso_hom_apply`, `Stacks.SheafOfModules.OModuleGlueData.chartIso_hom_restrictₛₗ`, `Stacks.SheafOfModules.OModuleGlueData.gluedModules_obj`, `Stacks.SheafOfModules.OModuleGlueData.restrict_gluedModules_obj`, `Stacks.SheafOfModules.OModuleGlueData.sectionsProduct_smul_apply`, `Stacks.SheafOfModules.OModuleGlueData.sections_eq`, `Stacks.SheafOfModules.OModuleGlueData.toGlueData_trans`, `Stacks.SheafOfModules.OModuleGlueData.trans_chartIso_hom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
