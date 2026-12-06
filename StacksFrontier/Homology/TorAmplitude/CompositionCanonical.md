# Additivity of amplitude for the canonical tensor

Module `StacksFrontier.Homology.TorAmplitude.CompositionCanonical`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`hasTorAmplitudeCanonical_derivedTensorProduct`: for an algebra `A → B` of commutative rings in one universe `u` and complexes `K`, `L` of `B`-modules in that universe, if `K` has canonical Tor amplitude `[a, b]` over `B` and the restriction of `L` to `A` has canonical amplitude `[c, d]`, then the restriction to `A` of their canonical derived tensor product over `B` has amplitude `[a + c, b + d]`. The proof specializes `hasTorAmplitudeIn_derivedTensor` to the canonical derived tensor products and the certificate `canonicalTensorComparison`, `canonicalTensorIsLeftDerived`.

The module docstring also announces the bound for restriction of scalars along a ring map of finite Tor dimension (Tag 066K), with a lift of modules to a common universe, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B66](https://stacks.math.columbia.edu/tag/0B66) | `hasTorAmplitudeCanonical_derivedTensorProduct` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/CompositionCanonical.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `StacksDraft.TorAmplitude.HasTorAmplitudeCanonicalLift`, `StacksDraft.TorAmplitude.hasTorAmplitudeCanonicalLift_restrictScalars_of_torDimensionLE`, `StacksDraft.TorAmplitude.hasTorAmplitudeCanonical_of_iso`, `StacksDraft.TorAmplitude.hasTorAmplitudeCanonical_restrictScalars_of_torDimensionLE`, `StacksDraft.TorAmplitude.moduleLift`, `StacksDraft.TorAmplitude.moduleLift_preservesFiniteColimits`, `StacksDraft.TorAmplitude.moduleLift_preservesFiniteLimits`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
