# Derived pullback preserves Tor amplitude

Module `StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.DerivedPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of ringed spaces whose spaces, structure sheaves and modules lie in one universe, and let Lf^* be `Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f`. `hasTorAmplitude_derivedPullback` (Tag 09U8) proves that if E ∈ D(𝒪_Y) has Tor amplitude in [a, b], so has Lf^*E ∈ D(𝒪_X). `hasTorAmplitude_derivedPullback_of_le` is the case a ≤ b.

For a ≤ b, the criterion `hasTorAmplitude_iff_exists_flat_representative` (Tag 08CI) represents E by a complex K of flat 𝒪_Y-modules vanishing outside [a, b]. Being bounded above with flat terms, K is K-flat, so the comparison Lf^*K → f^*K is an isomorphism (Tag 06YJ). The degreewise pullback f^*K is flat in each degree and zero outside [a, b], and the criterion on X concludes. For b < a the hypothesis gives Tor amplitude in [i + 1, i + 1] for each degree i, and the ordered case applies.

Both derived categories are the standard ones (`HasDerivedCategory.standard`, a local instance), so the hom universe is fixed here, while `HasTorAmplitude` allows any.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09U8](https://stacks.math.columbia.edu/tag/09U8) | `hasTorAmplitude_derivedPullback` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/DerivedPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
