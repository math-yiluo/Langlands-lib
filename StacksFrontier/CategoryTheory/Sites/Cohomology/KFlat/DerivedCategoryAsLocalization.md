# The derived category as a localization of K-flat complexes

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.KFlat.DerivedCategoryAsLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site whose morphism and ring universes agree, with sheafification of abelian sheaves, additive tensor products and existing tensor-product total complexes, the full subcategory of K-flat complexes in the homotopy category computes the derived category by localization at quasi-isomorphisms between its objects. Every complex has a quasi-isomorphism from a K-flat complex, giving the required left resolutions (`kFlatLocalizer_hasLeftResolutions`, Tag 06YS). Since quasi-isomorphisms are saturated and compatible with the triangulation, Tag 0GSL then makes the inclusion a localized equivalence (`kFlatLocalizer_isLocalizedEquivalence`). In particular `kFlatQ`, inclusion into the homotopy category followed by its derived localization, is itself a localization functor for the restricted quasi-isomorphisms (`kFlatQ_isLocalization`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/KFlat/DerivedCategoryAsLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
