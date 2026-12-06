# Tor amplitude of a direct sum, from the summands

Module `StacksFrontier.Topology.Sheaves.Cohomology.TorAmplitude.BiproductSum`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space (all universes equal) with a chosen derived category D(𝒪_X), and K, L objects of D(𝒪_X). Tor amplitude is the ringed-space predicate `HasTorAmplitude`: Hⁱ(K ⊗^L F) = 0 for every 𝒪_X-module F and every i outside [a, b].

- `hasTorAmplitude_biprod`: if K and L have Tor amplitude in [a, b], so does K ⊕ L. The split triangle K → K ⊕ L → L → K[1] is distinguished, and the result is clause (2) of Tag 08CJ (`FlatOpcycles.hasTorAmplitude_obj₂`) applied to it.
- `hasFiniteTorDimension_biprod`: if K and L have finite Tor dimension, so does K ⊕ L; for amplitudes [a, b] and [c, e] the sum has amplitude in [min(a, c), max(b, e)].

Both are the direction of Tag 08CK from the summands to the sum. The module docstring names a lemma for the converse direction; it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08CK](https://stacks.math.columbia.edu/tag/08CK) | `hasTorAmplitude_biprod` | from the summands to the sum, at the ringed-space Tor-amplitude predicate |
| [08CK](https://stacks.math.columbia.edu/tag/08CK) | `hasFiniteTorDimension_biprod` | finite Tor dimension, from the summands to the sum |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/BiproductSum.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
