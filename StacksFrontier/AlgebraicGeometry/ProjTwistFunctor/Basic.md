# The ring sheaf underlying Proj

Module `StacksFrontier.AlgebraicGeometry.ProjTwistFunctor.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an ℕ-graded commutative ring with grading `𝒜`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.projRingSheaf` is the structure sheaf of `Proj 𝒜` viewed as a sheaf of rings on its site of opens, the ring sheaf over which `AlgebraicGeometry.ProjectiveSpectrum.Proj.twistSheafOfModules` takes its modules. It is obtained by composing the commutative structure sheaf with the forgetful functor from commutative rings to rings (`sheafCompose`).

The module docstring also announces the twist by 𝒪(d) as an endofunctor of 𝒪-modules on Proj and its additivity and exactness properties; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjTwistFunctor/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjTwistFunctor.additive_twistFunctor`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.exact_map_and_epi_of_shortExact`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.isEquivalence_twistFunctor`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.preservesFiniteColimits_twistFunctor`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.preservesZeroMorphisms_twistFunctor`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.shortExact_map_twistFunctor`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.shortExact_map_twistFunctor_of_preservesMonomorphisms`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.twistFunctor`, `Stacks.AlgebraicGeometry.ProjTwistFunctor.twistFunctor_obj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
