# Compactness and weak generation along a left adjoint

Module `StacksFrontier.CategoryTheory.Triangulated.CompactGenerationAdjunction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an adjunction `L ⊣ R` of additive functors `L : C ⥤ D`, `R : D ⥤ C`, `isCompactObject_map_of_adjunction` takes a compact `K` of `C` to a compact `L K` when `R` preserves the coproducts of the size being tested. The additive Hom adjunction identifies both sides of the compactness comparison, using its naturality on the coproduct inclusions.

If `L` also commutes with integer shifts, `rightOrthogonal_shiftClosure_ofObj_map_of_adjunction` carries vanishing against all shifts of the `L (Q i)` at `E` to vanishing against all shifts of the `Q i` at `R E`. Therefore `isWeakTriangulatedGenerator_ofObj_map_of_reflects_isZero` transports a weakly generating family when `R` reflects zero objects; the singleton version does the same for a single generator. `isZero_of_isZero_obj_of_isIso_counit` gives the zero-reflection condition if the counit is invertible. Compactness and weak generation use distinct hypotheses.

The module docstring also lists the transport of generation under an invertible counit and the resulting compact generation of the target as main results; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/CompactGenerationAdjunction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 5 are kept. The 4 left out are not needed by the results for which the extract is made: `CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_ofObj_map_of_isIso_counit`, `CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_singleton_map_of_isIso_counit`, `CategoryTheory.Pretriangulated.isCompactlyGenerated_of_isIso_counit`, `CategoryTheory.Pretriangulated.isCompactlyGenerated_of_reflects_isZero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
