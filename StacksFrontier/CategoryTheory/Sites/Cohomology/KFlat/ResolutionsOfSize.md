# K-flat resolutions with independent site and module universes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.ResolutionsOfSize`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of rings on a site with weak sheafification of abelian sheaves and locally bijective weak equivalences, with object and morphism universes independent of the module universe, `Stacks.SheafOfModules.KFlatResolution.exists_kFlatResolution_ofSize` states that every complex admits a termwise epimorphic quasi-isomorphism from a K-flat complex of flat module sheaves (Tag 06YS); it assumes in addition that the tensor product is additive in each variable and that the tensor-product total complexes exist. The resolution ladder uses flat modules as resolving objects, since they contain zero, are closed under binary biproducts, and give enough epimorphisms to resolve every module; `exists_resolution_colimit_ofSize` presents the resolution as the colimit of a sequence of bounded-above complexes of flat modules.

The terms of the colimit remain flat (`isFlat_colimit_X_ofSize`), and the colimit is K-flat (`kFlat_colimit_of_isStrictlyLE_of_isFlat_ofSize`): each stage is K-flat by the bounded-above criterion, starting from a flat module in one degree (`kFlat_single_of_isFlat_ofSize`), and K-flatness passes to the sequential colimit. The file supplies the existence of total complexes (`hasTotal_ofSize`), exactness of sequential colimits and their commutation with tensor at the specified universes, as well as the weaker existence statement `exists_kFlat_quasiIso_ofSize` forgetting termwise flatness and epimorphy. The module docstring also announces existence of all colimits of module sheaves under a size condition, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06YS](https://stacks.math.columbia.edu/tag/06YS) | `exists_kFlatResolution_ofSize` | with the object and morphism universes of the site independent of the module universe, so that it applies at a site whose objects lie above the module universe |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/ResolutionsOfSize.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.KFlatResolution.hasColimits_ofSize`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
