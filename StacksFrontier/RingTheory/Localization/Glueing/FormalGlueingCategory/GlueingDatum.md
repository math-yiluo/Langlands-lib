# Modules with formal glueing data

Module `StacksFrontier.RingTheory.Localization.Glueing.FormalGlueingCategory.GlueingDatum`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix a commutative R-algebra S and a finite family fᵢ of elements of R. A glueing datum joins a module over S to modules over the principal localizations R[1/fᵢ], with isomorphisms on the overlaps.

`FormalGlueing.ModuleGlueingDatum` consists of an S-module G, an R[1/fᵢ]-module Mᵢ for each i, and two families of isomorphisms. The field `alpha` identifies the localization of G at the image of fᵢ with S ⊗_R Mᵢ as S-modules. The field `alphaIJ` compares Mᵢ localized at fⱼ with Mⱼ localized at fᵢ as R-modules. The laws require compatibility of the generic comparisons on each pairwise overlap and the cocycle identity on each triple overlap. `FormalGlueing.ModuleGlueingMap` consists of component maps respecting both comparisons, and `FormalGlueing.moduleGlueingCategory` composes them componentwise.

`FormalGlueing.compatibleSections` is the submodule of tuples (g, (mᵢ)) for which the comparison sends g/1 to 1 ⊗ mᵢ and each pair of localized local entries agrees under `alphaIJ`. The functor `FormalGlueing.compatibleSectionsFunctor` acts componentwise. In the other direction, `FormalGlueing.canonicalFunctor` attaches S ⊗_R M and the localizations of M to an R-module M. The natural transformation `FormalGlueing.canonicalSectionsUnit` sends m to the tuple with entries 1 ⊗ m and m/1.

`FormalGlueing.localizationComparisons` constructs the `LocalizationComparisons` identifying successive localization with localization at the union of the index sets. The construction uses the universal property of module localization, with formulas on denominator-one fractions. Tensor induction and localization extensionality then verify the laws of the canonical datum.

The category is built from the library’s explicit structures, parameterized by a comparison that preserves denominator-one fractions. The canonical functor uses the constructed comparison. The two rings may have independent universes, with the pieces in a common module universe. These constructions apply to arbitrary R-algebras S.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Localization/Glueing/FormalGlueingCategory/GlueingDatum.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
