# Absoluteness from K-injective resolutions

Module `StacksFrontier.AlgebraicGeometry.DerivedTildeEquivalence.AbsoluteRightDerived`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be an abelian category with a chosen derived category such that every cochain complex admits a quasi-isomorphism into a K-injective complex. Then `exists_isKInjective_iso_of_exists_quasiIso_isKInjective` represents every object of D(A) by a K-injective complex up to isomorphism. If RF is a right derived functor of F out of K(A), `isRightDerivedFunctor_comp_of_exists_quasiIso_isKInjective` says that G∘RF is right derived from G∘F for any G, using the postcomposed unit. The right-derived comparison is invertible on K-injectives, and comparison with the total right derivation of G∘F can be tested on those representatives. No exactness of G is needed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedTildeEquivalence/AbsoluteRightDerived.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
