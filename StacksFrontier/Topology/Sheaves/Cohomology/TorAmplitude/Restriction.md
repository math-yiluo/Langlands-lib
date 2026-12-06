# Tor amplitude restricts to an open subspace

Module `StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.Restriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, structure sheaf and modules lie in one universe, and U ⊆ X open; restriction is `restrictModules X U` of the namespace `AlgebraicGeometry.RingedSpace.PseudoCoherence`. The derived categories of X and of all its open subspaces are instance arguments with one common hom universe.

- `isFlat_restrictModules`: the restriction of a flat 𝒪_X-module to U is flat over 𝒪_X|_U; it is `AlgebraicGeometry.SheafOfModules.isFlat_restrictMod` restated.
- `hasTorAmplitude_restrictModules`: if a ≤ b and E ∈ D(𝒪_X) has Tor amplitude in [a, b], so has E|_U. By Tag 08CI, E is represented by a complex of flat modules concentrated in [a, b]; restriction keeps the terms flat and the zero terms zero, and the easy direction of Tag 08CI on U concludes.
- `hasFiniteTorDimension_restrictModules`: finite Tor dimension restricts to U, the interval [a, b] being widened to [min a b, max a b] so that the previous result applies.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/Restriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
