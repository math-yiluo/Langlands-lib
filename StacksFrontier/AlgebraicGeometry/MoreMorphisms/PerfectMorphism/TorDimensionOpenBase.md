# Checking Tor dimension of a derived direct image on base opens

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.TorDimensionOpenBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`hasTorAmplitude_restrictModules_iff_restrictFunctor` and `hasFiniteTorDimension_restrictModules_iff_restrictFunctor`: for an open V of a scheme S and E in D(𝒪_S), the restriction of E to V by the ringed-space functor and by the scheme-module functor along V.ι have the same Tor amplitude in [a, b], and so the same finite Tor dimension. An isomorphism of the two restricted objects transports the amplitude condition.

`locallyHasFiniteTorDimension_of_forall_affineOpen_restrictFunctor` uses the cover by affine opens to pass from finite Tor dimension on every such open to locally finite Tor dimension. For a quasi-compact, quasi-separated morphism f : X → S, `locallyHasFiniteTorDimension_derivedPushforward_of_forall_affineOpen` applies this argument to Rf_*E. The needed comparison is that the restriction to V agrees with the derived pushforward of the restriction of E to f⁻¹V (Tag 08FE). The theorem requires a finite Tor bound for each of these affine-open direct images and does not derive those bounds.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/TorDimensionOpenBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
