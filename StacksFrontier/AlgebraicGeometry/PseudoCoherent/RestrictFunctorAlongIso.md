# Derived restriction and pullback along scheme isomorphisms

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.RestrictFunctorAlongIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion, degreewise pullback preserves finite limits (instance `pullback_preservesFiniteLimits`) and its induced functor on derived categories is naturally isomorphic to that of restriction (`mapDerivedCategoryRestrictFunctorIsoPullback`). These follow from the comparison of the underived functors and exactness of restriction.

For a scheme isomorphism, `derivedPullbackObjIsoRestrictFunctor` identifies the derived pullback of a derived module sheaf with its restriction. Thus restriction along the isomorphism preserves sheaf-level pseudo-coherence (`RingedSpace.IsPseudoCoherent`, Stacks Tag 08CB), by the corresponding result for derived pullback: this is `isPseudoCoherent_restrictFunctor_mapDerivedCategory_of_isIso`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/RestrictFunctorAlongIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
