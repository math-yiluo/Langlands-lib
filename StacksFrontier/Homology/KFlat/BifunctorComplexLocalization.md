# Localization at quasi-isomorphisms of K-flat complexes

Module `StacksFrontier.Homology.KFlat.BifunctorComplexLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `F : A ⥤ B ⥤ D` be a bifunctor of abelian categories, additive in each variable, with all total complexes defined. `kFlatComplexQuasiIso F` is the class of quasi-isomorphisms between K-flat complexes, as a morphism property of the full subcategory `kFlatComplexes F` of complexes whose class in the homotopy category is K-flat for `F`.

`kFlatComplexQ_isLocalization`: assume `HasDerivedCategory B`, that the K-flat objects of the homotopy category are closed under isomorphisms, and that `kFlatQ F` exhibits the derived category as the localization of those objects at the quasi-isomorphisms between them. Then `kFlatComplexQ F`, the inclusion of the K-flat complexes followed by `DerivedCategory.Q`, is a localization functor at `kFlatComplexQuasiIso F`. It is the general localization statement for the complexes underlying a full subcategory of models of the homotopy category, applied to the K-flat objects.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/KFlat/BifunctorComplexLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
