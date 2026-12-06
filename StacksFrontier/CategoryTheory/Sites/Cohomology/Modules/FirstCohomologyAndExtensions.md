# First cohomology and extensions of the structure sheaf

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Modules.FirstCohomologyAndExtensions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings on a small site. The cohomological δ-functors Extⁿ(R, −) out of the unit module `SheafOfModules.unit R` (`extDeltaFunctorForUnit`) and Hⁿ(C,−) (`cohomologyDeltaFunctorAddCommGrp`, the right-derived δ-functor `universalCohomologyDeltaFunctor` of global sections pushed into abelian groups one universe up) are universal: their positive degrees vanish on injective objects. In degree zero both identify with global sections. On the Ext side this uses evaluation of a morphism out of the structure sheaf at its unit; on the cohomology side it uses left exactness of global sections.

The isomorphism `extCohomologyDeltaIso` extends the degree-zero comparison. In degree one it gives the additive equivalence `extOneEquivFirstCohomology`, natural in the coefficient module by `extOneEquivFirstCohomology_naturality`. The module docstring also announces that the equivalence sends the class of an extension to the coboundary of the unit section, and that this formula determines it; these results are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03F1](https://stacks.math.columbia.edu/tag/03F1) | `extOneEquivFirstCohomology` | canonical bijection |
| [03F1](https://stacks.math.columbia.edu/tag/03F1) | `extOneEquivFirstCohomology_naturality` | naturality |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Modules/FirstCohomologyAndExtensions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 23 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.SiteModules.extOneEquivFirstCohomology_extClass`, `Stacks.Cohomology.SiteModules.extOneEquivFirstCohomology_extClass_eq_coboundary`, `Stacks.Cohomology.SiteModules.extOneEquivFirstCohomology_unique`, `Stacks.Cohomology.SiteModules.extOneEquivFirstCohomology_unique_coboundary`, `Stacks.Cohomology.SiteModules.transported_δ_eq_canonical`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
