# Ringed sites and their morphisms

Module `StacksFrontier.CategoryTheory.Sites.Modules.RingedSite`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`RingedSite` bundles a category `C`, a Grothendieck topology `J` and a sheaf of commutative rings `O : Sheaf J CommRingCat.{w}`; its object, morphism and ring universes are independent. For `X Y : RingedSite.{u, u, w}`, a morphism `RingedSite.Hom X Y`, presenting a morphism X → Y, consists of a functor `u : Y.C ⥤ X.C`, the condition `isMorphismOfSites` that `u` is a morphism of sites, and a structure map `fsharp : O_Y ⟶ f_* O_X` into the direct image along `u`. The morphism structure takes a common universe for site objects and arrows.

The module docstring also announces composition of morphisms, the inverse-image form of the structure map and a sheaf-composition instance; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03AD](https://stacks.math.columbia.edu/tag/03AD) | `RingedSite` | part (1): ringed sites |
| [03AD](https://stacks.math.columbia.edu/tag/03AD) | `Hom` | part (2): morphisms of ringed sites |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 11.1.1 | `RingedSite` | ringed site |
| SGA | 4 IV 13.3 | `Hom` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/RingedSite.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 13 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.Hom.comp`, `AlgebraicGeometry.RingedSite.Hom.comp_fsharp`, `AlgebraicGeometry.RingedSite.Hom.comp_u`, `AlgebraicGeometry.RingedSite.Hom.fsharpPullback`, `AlgebraicGeometry.RingedSite.Hom.homEquiv_fsharpPullback`, `AlgebraicGeometry.RingedSite.Hom.isContinuous`, `AlgebraicGeometry.RingedSite.hasSheafCompose_forget₂_ringCat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
