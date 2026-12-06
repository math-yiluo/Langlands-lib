# K-flat resolutions from bounded-above flat stages

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.ResolutionsOnARingedSite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The site is small, with all universes equal, and has weak sheafification of abelian sheaves and locally bijective weak equivalences. A direct sum of extensions by zero of the structure sheaves of slices is flat (`isFlat_of_isSumOfExtensionByZeroStructureSheaves`), and a flat module placed in one degree is K-flat (`kFlat_single_of_isFlat`). The bounded-above complexes with such terms in the resolution ladder are therefore K-flat. The colimit calculation preserves termwise flatness (`isFlat_colimit_X`) and K-flatness (`kFlat_colimit_of_isStrictlyLE_of_isFlat`), since tensor products commute with sequential colimits and those colimits are exact.

The resulting resolution theorem `Stacks.SheafOfModules.KFlatResolution.exists_kFlatResolution` (Tag 06YS) gives a K-flat complex of flat terms mapping to the original complex by a termwise epimorphic quasi-isomorphism. The file also states the ladder-colimit formulation `exists_resolution_colimit`: a termwise epimorphic quasi-isomorphism from the colimit of a sequence of bounded-above complexes of flat modules.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [06YS](https://stacks.math.columbia.edu/tag/06YS) | `exists_kFlatResolution` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/ResolutionsOnARingedSite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
