# Derived pullback preserves pseudo-coherence

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.TransportAlongIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an arbitrary morphism of ringed spaces, `RingedSpace.KFlatDerivedPullback.isPseudoCoherent_derivedPullback` shows that the derived pullback of a pseudo-coherent object remains pseudo-coherent. This is the unbounded form of Stacks 09U7. It applies preservation of m-pseudo-coherence in each integer degree and then reassembles the conditions, through `isPseudoCoherent_iff_forall`, to obtain pseudo-coherence. The scheme version `Scheme.Hom.isPseudoCoherent_derivedPullback` applies the result to the underlying morphism of ringed spaces, without assuming an isomorphism or flatness. Both are stated with `HasDerivedCategory.standard` as a local instance.

The module docstring also announces the `m`-bounded scheme statement and results on finite Tor dimension that are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/TransportAlongIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Hom.isPseudoCoherentFrom_derivedPullback`, `AlgebraicGeometry.hasFiniteTorDimensionCanonical_appTop_of_hasTorAmplitudeOver_resLE`, `AlgebraicGeometry.hasFiniteTorDimensionCanonical_of_hasTorAmplitudeOver_resLE`, `AlgebraicGeometry.hasFiniteTorDimensionCanonical_restrictScalars_of_iso`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
