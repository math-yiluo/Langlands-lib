# Systems of arrows compatible with triangulated localization

Module `StacksFrontier.CategoryTheory.Triangulated.Localization.Pretriangulated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

By `Functor.isSaturated_and_isCompatibleWithTriangulation_inverseImage_isomorphisms`, the inverse image of isomorphisms under a shift-compatible triangulated functor of pretriangulated categories is saturated and compatible with the triangulation. By `CategoryTheory.Functor.isSaturated_and_isCompatibleWithTriangulation`, the same holds for a class `S` specified by `S f ↔ ∀ i : ℤ, IsIso (H.map (f⟦i⟧'))`, for a homological functor `H` into an abelian category. In both cases the class is identified with the class of morphisms whose cone lies in the relevant kernel. Triangle completion supplies the missing component, and in the homological case the long exact sequences detect that component as a quasi-isomorphism.

`Functor.isTriangulated_of_localization` concerns a triangulated localization functor `L : C ⥤ D` for `W` that is essentially surjective on arrows: if `F : C ⥤ E` is triangulated and `F'` is a lifting of `F` through `L`, then `F'` is triangulated for the shift commutation induced by the localization. The proof transports exactness along the isomorphism `L ⋙ F' ≅ F`.

The module docstring also announces that the pretriangulated structure on the localization is unique; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05R4](https://stacks.math.columbia.edu/tag/05R4) | `Functor.isSaturated_and_isCompatibleWithTriangulation_inverseImage_isomorphisms` |  |
| [05R5](https://stacks.math.columbia.edu/tag/05R5) | `CategoryTheory.Functor.isSaturated_and_isCompatibleWithTriangulation` |  |
| [05R7](https://stacks.math.columbia.edu/tag/05R7) | `isTriangulated_of_localization` | (2) |
| [05R2](https://stacks.math.columbia.edu/tag/05R2) | `CategoryTheory.MorphismProperty.IsCompatibleWithTriangulation` | a multiplicative system compatible with the triangulated structure |
| [05R2](https://stacks.math.columbia.edu/tag/05R2) | `CategoryTheory.MorphismProperty.IsCompatibleWithTriangulation.toIsCompatibleWithShift` | MS5, as stability under every shift `[n]`, `n : ℤ`; for a class with MS1 and MS6 this is equivalent to Stacks' form `f ∈ S ⇔ f[1] ∈ S` by Remark 0H30, `MorphismProperty.isCompatibleWithShift_iff_of_hasMS6` |
| [05R2](https://stacks.math.columbia.edu/tag/05R2) | `CategoryTheory.MorphismProperty.IsCompatibleWithTriangulation.compatible_with_triangulation` | MS6 |
| [05R7](https://stacks.math.columbia.edu/tag/05R7) | `CategoryTheory.Functor.isHomological_of_localization` | (1) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 2.2 | `inverseImage_isomorphisms_isCompatibleWithTriangulation` | partial |
| SGA | 4½ Etat_0 2.2 | `Functor.isSaturated_and_isCompatibleWithTriangulation_inverseImage_isomorphisms` | partial |
| SGA | 4½ Etat_0 Problem2 | `isTriangulated_of_localization` | G is exact |
| SGA | 4½ Etat_0 2.3.2 | `isTriangulated_of_localization` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/Localization/Pretriangulated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 17 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.Triangulated.Localization.existsUnique_pretriangulated_and_isTriangulated`, `pretriangulated_ext`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 2 others belong to declarations left out.
