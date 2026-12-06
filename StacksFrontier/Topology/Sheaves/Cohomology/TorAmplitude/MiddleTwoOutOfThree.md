# Tor amplitude of the middle term of a triangle

Module `StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.MiddleTwoOutOfThree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, structure sheaf and modules lie in one universe, with a derived category D(𝒪_X) of any hom universe. `hasTorAmplitude_obj₂` is clause (2) of Tag 08CJ for `Stacks.Cohomology.TorAmplitude.HasTorAmplitude`: in a distinguished triangle K → L → M → K[1] of D(𝒪_X), if K and M have Tor amplitude in [a, b], then so has L.

It is the abstract statement `TorAmplitude.hasTorAmplitude_obj₂`, for a family of triangulated endofunctors, applied to `tensorSingleFunctor X`, derived tensoring with F[0] for an 𝒪_X-module F; the proof only translates i ∉ [a, b] into i < a ∨ b < i and back.

The module docstring names clause (1) of Tag 08CJ and a direct-sum statement under names that no file of `StacksFrontier` declares.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08CJ](https://stacks.math.columbia.edu/tag/08CJ) | `hasTorAmplitude_obj₂` | (2), at the ringed-space Tor-amplitude predicate |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/MiddleTwoOutOfThree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
