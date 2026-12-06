# Comparing two models of a derived category

Module `StacksFrontier.Homology.DerivedCategory.ModelComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be an abelian category with two chosen derived-category models `h₁ : HasDerivedCategory.{w} C` and `h₂ : HasDerivedCategory.{z} C`, possibly in different universes. `StacksDraft.DerivedModel.modelEquiv h₁ h₂` is the equivalence between the two categories `DerivedCategory C`, taken from `StacksDraft.Perfect.derivedEquivalence`.

`modelCompQIso h₁ h₂` is an isomorphism from the first localization functor `Q` out of cochain complexes followed by this equivalence to the second `Q`. It is assembled from the factorizations of `Q` through the homotopy category (`quotientCompQhIso`) and from `Localization.compUniqFunctor`, which compares the two localizations of the homotopy category.

`modelEquiv_functor_additive`: the functor of the equivalence is additive, because its composite with the first localization of the homotopy category is isomorphic to the second, which is additive. No equality of the models is used.

The module docstring also announces a comparison in the other direction with a factorization identity, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/ModelComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `StacksDraft.DerivedModel.modelInverseCompQIso`, `StacksDraft.DerivedModel.modelInverseCompQIso_fac`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
