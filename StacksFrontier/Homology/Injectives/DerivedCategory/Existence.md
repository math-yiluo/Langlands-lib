# A small model of the derived category

Module `StacksFrontier.Homology.Injectives.DerivedCategory.Existence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`hasDerivedCategory_of_isGrothendieckAbelian` (Tag 079Q): an abelian category `C` that is Grothendieck abelian in the universe `w` (`IsGrothendieckAbelian.{w} C`) has a derived category with morphism types in `w` (`HasDerivedCategory.{w} C`). In the standard model, every object comes from the homotopy category, which is locally small in `w` as a quotient of the category of complexes; maps into a K-injective resolution of the target show each derived morphism type to be small in `w`, so a localization with morphisms in `w` exists.

`kInjectiveResolutionHomMap K L`, for `C` Grothendieck abelian with a derived category: the map from homotopy classes of maps from `K` to the chosen K-injective resolution of `L` to derived morphisms `K → L`, obtained by localizing and composing with the inverse of the image of the resolution map `L → R`. The module docstring announces that this map is bijective; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [079Q](https://stacks.math.columbia.edu/tag/079Q) | `hasDerivedCategory_of_isGrothendieckAbelian` | existence of the derived category |
| [079Q](https://stacks.math.columbia.edu/tag/079Q) | `instIsGrothendieckAbelianModuleCat` | modules over a ring |
| [079Q](https://stacks.math.columbia.edu/tag/079Q) | `SheafOfModules.instIsGrothendieckAbelian` | sheaves of modules on a ringed site |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 I 3.2.1 | `SheafOfModules.instIsGrothendieckAbelian` | special case |
| SGA | 4 II 6.7 | `SheafOfModules.instIsGrothendieckAbelian` | special case |
| SGA | 6 I 1.3 | `SheafOfModules.instIsGrothendieckAbelian` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Injectives/DerivedCategory/Existence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Injectives.kInjectiveResolutionHomMap_bijective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
