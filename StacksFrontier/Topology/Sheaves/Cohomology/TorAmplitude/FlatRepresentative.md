# A bounded flat representative gives Tor amplitude

Module `StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.FlatRepresentative`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, structure sheaf and modules lie in one universe, with a derived category D(𝒪_X) of any hom universe. `hasTorAmplitude_of_flat_representative` is the easy direction of Tag 08CI: if E ∈ D(𝒪_X) is isomorphic to the image of a complex K of flat 𝒪_X-modules with Kⁱ = 0 for every i ∉ [a, b], then E has Tor amplitude in [a, b] in the sense of `Stacks.Cohomology.TorAmplitude.HasTorAmplitude`. No hypothesis a ≤ b is needed.

The proof: K is bounded above with flat terms, hence K-flat (Tag 06YQ), so for an 𝒪_X-module F the derived tensor product E ⊗^L F[0] of `derTensor` is computed by the total complex of K ⊗ F[0]. Its terms are Kⁱ ⊗ F, which vanish outside [a, b], and so does its cohomology.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/FlatRepresentative.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
