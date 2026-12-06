# Strict perfection, open restriction, and pseudo-coherence

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.TriangleLemmas`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Restriction of module sheaves to an open of a ringed space is additive (`restrictModules_additive`). For an additive functor `F`, `CategoryTheory.Functor.retractMapBiproduct` exhibits `F(⨁ f)` as a retract of `⨁ F(f)`, without preservation of biproducts; with it, restriction preserves being a direct summand of a finite free module (`isDirectSummandOfFiniteFree_restrictModules`), so `isStrictlyPerfect_restrictComplex` shows that restriction preserves strict perfection of complexes. A strictly perfect complex supplies its own approximation, with the identity map, which proves that it and its derived object are pseudo-coherent (`isPseudoCoherentComplex_of_isStrictlyPerfect`, `isPseudoCoherent_Q_obj_of_isStrictlyPerfect`). A zero object of the derived category is pseudo-coherent (`isPseudoCoherent_of_isZero`).

The file also proves monotonicity in the degree threshold (`IsPseudoCoherentComplexFrom.mono`, `IsPseudoCoherentFrom.mono`): an m-pseudo-coherent complex or derived object is m′-pseudo-coherent for m′≥m, since the same approximation already induces an isomorphism above m. A pseudo-coherent derived object is m-pseudo-coherent for every m (`IsPseudoCoherent.isPseudoCoherentFrom`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/TriangleLemmas.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 13 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.IsPseudoCoherentComplex.isPseudoCoherentComplexFrom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
