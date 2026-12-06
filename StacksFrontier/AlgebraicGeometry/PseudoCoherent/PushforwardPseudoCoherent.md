# Local retracts of finite free modules and finite-type generation

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.PushforwardPseudoCoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let P be strictly perfect on a ringed space and have zero cohomology above m. For every j ≥ m, `exists_isDirectSummandOfFiniteFreeOver_cycles` shows that the cycles in degree j are locally retracts of finite free sheaves: every point of an open `W` has a smaller open neighbourhood `W'` over which `IsDirectSummandOfFiniteFreeOver` holds, that is, the restriction of the cycles to the slice over `W'` is a retract of the restriction of some `𝒪_X^{⊕n}`. The induction starts above a degree beyond which P vanishes (`exists_forall_gt_isZero`), where the cycles vanish too. Vanishing cohomology in degree j+1 makes the map from the j-th term onto the next cycles an epimorphism. A local splitting when those cycles are a finite-free retract gives the preceding cycles as a retract as well (`exists_isDirectSummandOfFiniteFreeOver_cycles_succ`, using Stacks 08C6 over an open subset).

`isFiniteType_of_exists_local_free_epi` separately derives finite type of a module sheaf from local epimorphisms from finite free sheaves, through the local generators `localGeneratorsDataOfLocalFreeEpi` indexed by the points of the space. These are ingredients for pseudo-coherence arguments, not a theorem on preservation by pushforward here.

The module docstring also announces that the top cohomology sheaf `H^m` of such a complex is locally a quotient of a finite free module and is of finite type; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/PushforwardPseudoCoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 11 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.exists_epi_free_over_homology`, `AlgebraicGeometry.RingedSpace.finiteFreeOverRetract`, `AlgebraicGeometry.RingedSpace.isFiniteType_homology_of_isStrictlyPerfect`, `AlgebraicGeometry.RingedSpace.overFunctor_isLeftAdjoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
