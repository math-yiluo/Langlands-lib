# Essentially constant pro-objects

Module `StacksFrontier.CategoryTheory.EssentiallyConstant.ProObject`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a diagram `M : J ⥤ C`, `IsEssentiallyConstantWith M c i s` says that the cone `c` and the map `s : M.obj i ⟶ c.pt` exhibit `M` as essentially constant: `c.π.app i ≫ s = 𝟙 c.pt`, and for each `j` there are `k`, `σ : k ⟶ i` and `τ : k ⟶ j` with `M.map τ = M.map σ ≫ s ≫ c.π.app j`. `IsEssentiallyConstantPro M` is the existence of such `c`, `i`, `s`. No cofilteredness of the index category is assumed.

Passing to the opposite category turns this data into the corresponding ind-object cocone and splitting (`isEssentiallyConstantWith_op`); passing back recovers the cone data (`isEssentiallyConstantWith_of_op`). Thus `isEssentiallyConstantPro_iff_op`: `M` is essentially constant as a pro-object exactly when `M.op` is an essentially constant ind-object.

The module docstring also announces three Hom-colimit criteria equivalent to essential constancy; they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05PU](https://stacks.math.columbia.edu/tag/05PU) | `IsEssentiallyConstantPro` | (2), cofiltered case: the predicate that M is essentially constant |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/EssentiallyConstant/ProObject.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 8 are kept. The 6 left out are not needed by the results for which the extract is made: `CategoryTheory.EssentiallyConstantPro.HasConeWithBijectiveHomColimit`, `CategoryTheory.EssentiallyConstantPro.HasLimitWithBijectiveHomColimit`, `CategoryTheory.EssentiallyConstantPro.HasReflectionWithBijectiveHomColimit`, `CategoryTheory.EssentiallyConstantPro.essentiallyConstantPro_tfae`, `CategoryTheory.EssentiallyConstantPro.isEssentiallyConstantWith_of_bijective_homComparison`, `CategoryTheory.EssentiallyConstantPro.isEssentiallyConstantWith_of_bijective_homComparisonInv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
