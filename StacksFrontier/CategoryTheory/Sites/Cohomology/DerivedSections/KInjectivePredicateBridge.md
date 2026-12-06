# Two equivalent forms of K-injectivity

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.KInjectivePredicateBridge`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isKInjectiveHomotopyCategory_iff_isKInjective` identifies the condition `IsKInjectiveHomotopyCategory I` that all homotopy-category maps from acyclic complexes to I vanish with Mathlib's class `CochainComplex.IsKInjective I`, that every chain map from such a complex is null-homotopic. This comparison is for cochain complexes indexed by ℤ in an abelian category. The declaration is an alias of `Stacks.Injectives.isKInjectiveHomotopyCategory_iff_isKInjective`, which is proved in another file: the quotient to the homotopy category is full and its relation on chain maps is homotopy, so either property gives the other.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/KInjectivePredicateBridge.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
