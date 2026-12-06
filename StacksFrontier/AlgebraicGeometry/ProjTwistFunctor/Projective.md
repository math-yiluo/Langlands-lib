# Twisting sheaves on projective space over a ring

Module `StacksFrontier.AlgebraicGeometry.ProjTwistFunctor.Projective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative ring, n ∈ ℕ and d ∈ ℤ. `Stacks.AlgebraicGeometry.ProjTwistFunctor.projectiveTwistingSheaf` defines 𝒪_{ℙⁿ_R}(d) as the pullback of the degree-d twisting sheaf of integral projective space. The base-change projection `projectiveSpaceOver.toIntegralAtUniverse` supplies the pullback, and the integral twisting sheaf is formed with the usual total-degree grading on the polynomial ring in n+1 variables. The module docstring also announces the twist by this sheaf as an endofunctor of modules on ℙⁿ_R and its exactness properties; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistFunctor/Projective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjTwistFunctor.additive_projectiveTwistFunctor`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.exact_map_and_epi_of_shortExact_projective`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.isEquivalence_projectiveTwistFunctor`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.preservesFiniteColimits_projectiveTwistFunctor`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.preservesZeroMorphisms_projectiveTwistFunctor`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.projectiveTwistFunctor`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.projectiveTwistFunctor_obj`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.shortExact_map_projectiveTwistFunctor`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.shortExact_map_projectiveTwistFunctor_of_preservesMonomorphisms`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
