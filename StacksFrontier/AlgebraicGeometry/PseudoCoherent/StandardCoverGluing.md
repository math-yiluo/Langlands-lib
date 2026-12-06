# Local derived-pushforward comparisons and the zero case

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.StandardCoverGluing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A complex with every term zero is m-pseudo-coherent at any m (`isPseudoCoherentComplexFrom_of_forall_isZero`): the zero complex gives a strictly perfect approximation. Hence a zero object of the derived category is m-pseudo-coherent for every m (`IsPseudoCoherentFrom.of_isZero`).

For a closed immersion i and an open W of its target, `isPseudoCoherentFrom_derivedRestrictModules_of_morphismRestrict` transports m-pseudo-coherence of the derived pushforward along the restricted immersion to that of the restriction of the original derived pushforward. It identifies the two objects via the derived restriction–pushforward isomorphism and the scheme/ringed-space comparisons; it is the converse of `IsPseudoCoherentFromAfterPushforward.morphismRestrict`. The derived categories are those of `HasDerivedCategory.standard`, made a local instance.

The module docstring announces Tag 09VE (gluing along a standard affine open cover, under side conditions) and its local step; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/StandardCoverGluing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.exists_isPseudoCoherentFromAfterPushforward_of_forall_basicOpen`, `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_morphismRestrict_basicOpen`, `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFrom_some_iff_forall_basicOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
