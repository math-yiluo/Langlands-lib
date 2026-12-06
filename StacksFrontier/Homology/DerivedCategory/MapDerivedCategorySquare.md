# Descending a commuting square to derived categories

Module `StacksFrontier.Homology.DerivedCategory.MapDerivedCategorySquare`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`CategoryTheory.Functor.stacksMapDerivedCategorySquareIso`: let `T : C₁ ⥤ C₂`, `L : C₁ ⥤ C₃`, `R : C₂ ⥤ C₄`, `B : C₃ ⥤ C₄` be additive functors between abelian categories with derived categories, each preserving finite limits and finite colimits. An isomorphism `e : T ⋙ R ≅ L ⋙ B` induces an isomorphism `T.mapDerivedCategory ⋙ R.mapDerivedCategory ≅ L.mapDerivedCategory ⋙ B.mapDerivedCategory` of functors on unbounded derived categories.

It is defined by `Localization.liftNatIso` along the localization `DerivedCategory.Q`: after composing with `Q`, both sides are identified with functors on cochain complexes by `mapDerivedCategoryFactors` for each factor, and between these `e` is transported to complexes by `mapHomologicalComplexCompIso`.

The module docstring also announces a formula for the component at a localized complex, which the file does not contain, and names the definition without its `stacks` prefix.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/MapDerivedCategorySquare.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.mapDerivedCategorySquareIso_hom_app_Q`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Functor.mapDerivedCategorySquareIso` is `CategoryTheory.Functor.stacksMapDerivedCategorySquareIso` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
