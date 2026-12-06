# Relative pseudo-coherence after a closed-immersion pushforward

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.DerivedPushforwardRelative`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsPseudoCoherentFrom.of_iso` and `IsPseudoCoherent.of_iso` preserve the respective properties under isomorphism in the derived category. `IsPseudoCoherentFromAfterPushforward.of_iso` likewise changes the representative of the input object without changing the relative predicate.

For a closed immersion i : X ↪ Y of schemes, pushforward preserves finite colimits (the instance `preservesFiniteColimits_pushforward_of_isClosedImmersion`) and is exact. `quasiIso_isInvertedBy_pushforward` therefore sends quasi-isomorphisms of complexes to isomorphisms after localization. `isPseudoCoherentFromAfterPushforward_iff` identifies the property phrased using a cocone for a right-derived value with m-pseudo-coherence of the image under the functor induced on derived categories by exact pushforward. The canonical cocone gives one implication, and uniqueness of a right-derived value gives the comparison for any witnessing cocone. This equivalence compares formulations on Y; it does not assert that pseudo-coherence on X follows from that on Y.

The module docstring also announces invariance under isomorphism of relative pseudo-coherence for a morphism of schemes; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/DerivedPushforwardRelative.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Hom.IsPseudoCoherent.of_iso`, `AlgebraicGeometry.Scheme.Hom.IsPseudoCoherentFrom.of_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
