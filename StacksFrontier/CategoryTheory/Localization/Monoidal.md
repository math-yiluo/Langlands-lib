# Monoidal structures on localization targets

Module `StacksFrontier.CategoryTheory.Localization.Monoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `L : C ⥤ D` be a localization functor for a monoidal morphism property W of a monoidal category C, and let `L.obj (𝟙_ C) ≅ u` be an isomorphism to an object u of D. `Localization.monoidalCategoryStruct` puts on D the tensor product, whiskerings, associator and unitors induced by L, with tensor unit u. `monoidalCategory` adds the coherence laws, taken from Mathlib's localized monoidal construction, and `coreMonoidal` makes L a monoidal functor for this structure, with unit isomorphism the inverse of the chosen one.

If C is braided, `braidedCategory` induces a braiding on D; the two hexagon identities are checked on images of objects of C, by extensionality of natural transformations along the localization. If C is symmetric, `symmetricCategory` extends this braiding to a symmetric structure. All five are definitions, not instances, and they are built on D itself, not on Mathlib's `LocalizedMonoidal` synonym.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Localization/Monoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
