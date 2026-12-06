# An exact functor commutes with cohomology of complexes

Module `StacksFrontier.Topology.Sheaves.Cohomology.SupportedComplexes.ExactFunctorDerivedHomology`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C and D be abelian categories and F : C → D an additive functor that preserves finite limits and finite colimits, that is, an exact functor. Complexes are cochain complexes indexed by ℤ.

- `exactFunctorHomologyIso F n`: a natural isomorphism Hⁿ(F(K)) ≅ F(Hⁿ(K)) for complexes K, where F(K) is F applied termwise; it is assembled from Mathlib's `ShortComplex.mapHomologyIso`.
- `exactFunctorDerivedHomologyIso F n`: the same isomorphism on unbounded derived categories, Hⁿ(F(K)) ≅ F(Hⁿ(K)) for K in D(C), with F acting by `F.mapDerivedCategory`. It is obtained from the first by the universal property of the localization `DerivedCategory.Q`.

The derived categories of C and D may be taken in independent universes w₁ and w₂. Nothing here involves ringed spaces or sheaves.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/SupportedComplexes/ExactFunctorDerivedHomology.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
