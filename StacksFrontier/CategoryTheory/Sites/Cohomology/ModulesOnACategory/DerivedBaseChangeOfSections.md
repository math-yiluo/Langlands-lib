# Recognizing the derived base-change comparison

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.DerivedBaseChangeOfSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a homomorphism of commutative rings and a supplied left derived model of extension of scalars, `derivedExtensionScalarsAdjunction_homEquiv_symm` shows that on localized complexes the inverse adjunct map for derived extension and restriction is computed by the comparison to termwise extension followed by the ordinary adjunct map. This identifies two tests for a complex along a fixed restriction arrow with commutative coefficient rings. In `isIso_comparison_Q_iff_isLeftDerived`, if a functor and comparison are supplied exhibiting left derived extension, then for any base-change datum `bc` and any complex `P` the comparison `comparison bc a (Q P)` is invertible exactly when the comparison via the termwise extension of the section complexes is invertible. This does not assert that termwise extension alone computes derived extension.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/DerivedBaseChangeOfSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
