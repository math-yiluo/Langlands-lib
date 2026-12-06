# Right derivation on K-injective complexes

Module `StacksFrontier.Algebra.Homology.DerivedCategory.KInjectiveLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a Grothendieck abelian category C, `enoughKInjectives` provides a quasi-isomorphism from every integer cochain complex to a K-injective complex, using the functorial resolution. For any functor from K(C) to a category H and a right derived functor with its comparison, `derivedUnit_isIsoOnKInjective` shows that the comparison is invertible at K-injective complexes.

`natTrans_isIso_of_kInjectives` detects invertibility of a transformation on D(C) at those objects: every object of D(C) is isomorphic to the localization of a K-injective complex. Conversely, for a proposed right derived functor, `rightDerived_of_kInjectives` derives its universal property from invertibility of its comparison on K-injectives, by comparing it with a total right derived functor.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/KInjectiveLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
