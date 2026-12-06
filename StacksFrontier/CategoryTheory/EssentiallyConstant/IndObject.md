# Essentially constant ind-objects

Module `StacksFrontier.CategoryTheory.EssentiallyConstant.IndObject`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a diagram `M : J ⥤ C`, `IsEssentiallyConstantWith M t i r` says that the cocone `t` and the map `r : t.pt ⟶ M.obj i` witness essential constancy: `r` splits the coprojection at `i` (`r ≫ t.ι.app i = 𝟙 t.pt`), and for each `j` there are `k`, `σ : i ⟶ k` and `τ : j ⟶ k` with `M.map τ = t.ι.app j ≫ r ≫ M.map σ`. `IsEssentiallyConstantInd M` is the existence of such `t`, `i`, `r`. No filteredness of the index category is assumed.

`IsEssentiallyConstantWith.isColimit`: any witnessing cocone is colimiting. For another cocone `s` the map out of `t.pt` is `r ≫ s.ι.app i`. The refinement condition gives compatibility at each stage and the splitting gives uniqueness.

The module docstring also announces three Hom-set criteria equivalent to essential constancy; they are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05PU](https://stacks.math.columbia.edu/tag/05PU) | `IsEssentiallyConstantWith` | (1), filtered case, conditions (a) and (b) with value t.pt |
| [05PU](https://stacks.math.columbia.edu/tag/05PU) | `IsEssentiallyConstantInd` | (1), filtered case: the predicate that M is essentially constant |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 I 8.4.4 | `IsEssentiallyConstantWith` |  |
| SGA | 4 I 8.4.4 | `IsEssentiallyConstantInd` |  |
| SGA | 4 I 8.7.1.7 | `IsEssentiallyConstantInd` |  |
| SGA | 4 I 8.7.1.7 | `IsEssentiallyConstantWith.isColimit` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/EssentiallyConstant/IndObject.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 6 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 6 others belong to declarations left out.
