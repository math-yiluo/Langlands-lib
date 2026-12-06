# Exactness of tensoring by an invertible module sheaf

Module `StacksFrontier.AlgebraicGeometry.ProjTwistFunctor.TensorExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒪 be a presheaf of commutative rings on a site (C, J) that is a sheaf of rings, where presheaves of abelian groups have weak sheafification and the weak equivalences between them are the locally bijective maps. For a fixed sheaf of 𝒪-modules L, the instance `additive_tensorRightFunctor` proves that tensoring on the right by L, ℱ ↦ (ℱ ⊗ L)^#, is additive: the functor is forgetting to presheaves, the presheaf tensor product with L, and sheafification, each additive.

`isEquivalence_tensorRightFunctor_of_isInvertible` proves that this is an equivalence when the fixed sheaf is invertible. The theorem `shortExact_map_tensorRightFunctor` shows that if this tensor functor is an equivalence, it carries every short exact sequence of module sheaves to a short exact sequence.

The module docstring also announces right exactness of tensoring with an arbitrary module sheaf and short exactness for a flat one; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistFunctor/TensorExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.ProjTwistFunctor.exact_map_and_epi_of_shortExact`, `Stacks.ProjTwistFunctor.preservesFiniteColimits_tensorRightFunctor`, `Stacks.ProjTwistFunctor.shortExact_map_tensorRightFunctor_of_preservesMonomorphisms`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
