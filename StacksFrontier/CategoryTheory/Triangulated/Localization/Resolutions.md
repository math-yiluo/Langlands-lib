# Localizing through a full subcategory with resolutions

Module `StacksFrontier.CategoryTheory.Triangulated.Localization.Resolutions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `P` be a triangulated subcategory (`P.IsTriangulated`) of a pretriangulated category `C` and `W` a saturated class of morphisms of `C` compatible with the triangulation. By `isSaturated_and_isCompatibleWithTriangulation_inverseImage_ι_and_isLocalizedEquivalence`, its inverse image `W.inverseImage P.ι` in `P` is still saturated and compatible with the triangulation, and if every object of `C` admits a left resolution, an arrow in `W` from an object of `P`, the inclusion induces an equivalence after localization. The first two claims hold because `W.inverseImage P.ι` is the class of morphisms inverted by the triangulated functor `P.ι ⋙ W.Q`. For the equivalence, the induced functor is shown to be essentially surjective, full and faithful: the proof uses right fractions and replaces their intermediate objects by resolutions, and fullness of `P.ι` then brings the relevant morphisms into `P`.

The module docstring also announces that the induced functor is triangulated; that result is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 2.4.2 | `isSaturated_and_isCompatibleWithTriangulation_inverseImage_ι_and_isLocalizedEquivalence` | (a) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/Localization/Resolutions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `CategoryTheory.ObjectProperty.isSaturated_and_isCompatibleWithTriangulation_inverseImage_ι_and_isTriangulated`, `isTriangulated_localizedFunctor_of_isTriangulated`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
