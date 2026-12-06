# Naturality of computing derived sections on K-injectives

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedSections.KInjectiveSectionsNaturality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism t : I ⟶ J of K-injective cochain complexes of sheaves of modules on a ringed site, `globalSectionsKInjectiveIso_naturality` says that the comparison `globalSectionsKInjectiveIso` between the class of the complex of global sections and RΓ(C, -) is natural: the class of the induced map of global-section complexes followed by the comparison at J equals the comparison at I followed by RΓ(C, t). The proof chains the naturality squares of the four pieces of the comparison: the identification of the quotient through the homotopy category with the quotient from complexes (at both ends), the factorisation of degreewise global sections through the homotopy category, and the unit of the derived functor.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/KInjectiveSectionsNaturality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
