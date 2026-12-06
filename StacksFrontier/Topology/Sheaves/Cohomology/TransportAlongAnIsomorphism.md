# Tor amplitude along an isomorphism of ringed spaces

Module `StacksFrontier.Topology.Sheaves.Cohomology.TransportAlongAnIsomorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let e : X ≅ Y be an isomorphism of ringed spaces (one universe), with the standard derived categories, and let Le^* be the derived pullback `derivedPullback e.hom`. `hasTorAmplitude_derivedPullback_iff` proves that E ∈ D(𝒪_Y) has Tor amplitude in [a, b] if and only if Le^*E does. One direction is `hasTorAmplitude_derivedPullback` for e.hom; for the other, the same result along e.inv gives the Tor amplitude of the pullback of Le^*E along e.inv, which is isomorphic to E by `derivedPullbackHomInvIso`, and `hasTorAmplitude_of_iso` concludes.

`ringedSpaceIsoOfSchemeIso` turns an isomorphism of schemes into one of their underlying ringed spaces, and `hasTorAmplitude_derivedPullback_scheme_iff` is the same equivalence for an isomorphism of schemes.

The module docstring also announces the same transport for perfectness; the file does not hold it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/TransportAlongAnIsomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.TransportAlongIso.isPerfect_derivedPullback_iff`, `Stacks.Cohomology.TransportAlongIso.isPerfect_derivedPullback_scheme_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
