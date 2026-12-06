# Triangulated exactness of unbounded right derived functors

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.Exactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose every cochain complex of an abelian category admits a K-injective resolution and F is a triangulated functor from its homotopy category to a pretriangulated category. The theorem `isTriangulated_of_isRightDerivedFunctor` proves that a supplied right derived functor along the quasi-isomorphisms is triangulated at the shift commutation obtained from derivation.

A derived morphism can be lifted between K-injective models. Its cone triangle is a distinguished triangle of the homotopy category whose third object is again K-injective, since K-injective complexes are the right orthogonal of the acyclic ones; the unit α is invertible at all three K-injective objects. The left-extension criterion for triangulated functors then transfers exactness.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/UnboundedDerivedFunctor/Exactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
