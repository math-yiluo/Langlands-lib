# Degree-zero cohomology after a left exact functor

Module `StacksFrontier.Algebra.Homology.RightDerivedCoEdgeIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive functor `Q : B ⥤ D` between abelian categories that preserves finite limits and an `ℕ`-indexed cochain complex `C` in `B`, the instance `isIso_homologyToMapHomology_zero` makes the comparison `homologyToMapHomology Q C 0 : H⁰(Q C) ⟶ Q(H⁰ C)` invertible. There is no incoming differential in degree zero, so both cohomology objects are the kernels of the outgoing differential. `Q` preserves the kernel, so the comparison is a composite of three isomorphisms: the inverse of the projection onto `H⁰(Q C)`, the comparison of cycles, and `Q` applied to the projection onto `H⁰ C`. This is the degree-zero comparison, not a general positive-degree assertion.

The module docstring also announces that the co-edge morphism of a pair of functors is an isomorphism in degree zero; the file does not contain it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/RightDerivedCoEdgeIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.RightDerivedCoEdge.isIso_homologyFunctorToMapHomology_zero`, `Stacks.Cohomology.RightDerivedCoEdge.isIso_secondEdge_app_zero`, `Stacks.Cohomology.RightDerivedCoEdge.isIso_secondEdge_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
