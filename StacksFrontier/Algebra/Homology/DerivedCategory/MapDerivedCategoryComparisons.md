# Comparisons for exact functors on derived categories

Module `StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryComparisons`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For exact additive functors between abelian categories with chosen derived categories, `mapDerivedCategoryIsoOfNatIso` turns an isomorphism F ≅ G into an isomorphism of the functors induced on derived categories, by lifting the degreewise isomorphism through the localization Q. For a composite, `mapDerivedCategoryCompLiftingIso` chains the two canonical factorizations to show that the composite of the induced functors lifts the composite on cochain complexes (the instance `liftingMapDerivedCategoryComp`), and `mapDerivedCategoryCompIso` identifies the functor induced by F ⋙ G with that composite.

For a natural transformation η between two functors, the objects at which η is invertible are closed under isomorphism (`isIso_app_isClosedUnderIsomorphisms`). For triangulated functors and a shift-compatible η they form a triangulated subcategory (`isIso_app_isTriangulated`): they contain a zero object, are stable under shifts, and satisfy two-out-of-three on distinguished triangles, by the corresponding property of morphisms of distinguished triangles. If both functors carry a cocone to a colimit cocone and η is invertible on the diagram, it is invertible at the apex (`isIso_app_of_isColimit`); `isIso_app_colimit_of_preserves` is the case of a chosen colimit preserved by both functors.

The results on retracts, on closure under colimits of a shape, on shift compatibility of lifted transformations and on values at complexes, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategoryComparisons.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 8 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
