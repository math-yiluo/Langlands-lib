# Transporting a local free rank by pullback

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FreeRankLocusPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`FreeAtPointOfRank F x r` says that F is finite locally free of rank r on some open neighbourhood of x. An isomorphism of modules transports it (`freeAtPointOfRank_of_moduleIso`), and an isomorphism of the restriction of M to an open W with the free module on n generators gives it with rank n at every point of W (`freeAtPointOfRank_of_restrict_iso_free`). The theorem `freeAtPointOfRank_pullback` pulls a witnessing neighbourhood back along any scheme morphism and preserves the rank.

Reflection goes in the other direction for a scheme isomorphism (`freeAtPointOfRank_of_pullback_isIso`), by its inverse. It also holds for an open immersion (`freeAtPointOfRank_of_isOpenImmersion`), by identifying its source with the open image. There is no reflection assertion for arbitrary morphisms.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FreeRankLocusPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
