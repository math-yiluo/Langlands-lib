# Varieties over a field

Module `StacksFrontier.AlgebraicGeometry.Variety.Defs.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.StacksIsVariety` is the predicate on an explicit structure morphism f : X → Spec k, with X and k in the same universe, requiring X integral and f separated, locally of finite type, and quasi-compact. The last two conditions together express finite type. Neither properness nor smoothness is part of the definition. The module docstring also announces classes of proper and of smooth varieties with their characterizations; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [020D](https://stacks.math.columbia.edu/tag/020D) | `StacksIsVariety` |  |
| [03RE](https://stacks.math.columbia.edu/tag/03RE) | `StacksIsVariety` | the variety clause |
| [04L1](https://stacks.math.columbia.edu/tag/04L1) | `AlgebraicGeometry.IsAffine` | affine_variety_2 |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 1.7.1 | `AlgebraicGeometry.IsAffine` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Defs/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 6 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.IsVariety` is `AlgebraicGeometry.StacksIsVariety` here; `AlgebraicGeometry.IsVariety.mk` is `AlgebraicGeometry.StacksIsVariety.mk` here; `AlgebraicGeometry.IsVariety.toIsIntegral` is `AlgebraicGeometry.StacksIsVariety.toIsIntegral` here; `AlgebraicGeometry.IsVariety.toIsSeparated` is `AlgebraicGeometry.StacksIsVariety.toIsSeparated` here; `AlgebraicGeometry.IsVariety.toLocallyOfFiniteType` is `AlgebraicGeometry.StacksIsVariety.toLocallyOfFiniteType` here; `AlgebraicGeometry.IsVariety.toQuasiCompact` is `AlgebraicGeometry.StacksIsVariety.toQuasiCompact` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
