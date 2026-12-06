# Tor amplitude at the canonical derived tensor

Module `StacksFrontier.Homology.TorAmplitude.CanonicalCertificate`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R` (modules in the universe of `R`) and an `R`-module `M`, `canonicalTensorComparison R M` is the natural map from derived tensoring with `M[0]` in `canonicalDerivedTensorProduct R`, read on complexes through the localization `Q`, to termwise tensoring by `M` followed by `Q`. The instance `isLeftDerivedFunctor_canonicalTensorComparison` (and its `∀`-form `canonicalTensorIsLeftDerived`) proves that this exhibits `- ⊗ᴸ M[0]` as the total left derived functor of termwise tensoring by `M`; `canonicalCertifiedDerivedTensoring` packages the data as a `CertifiedDerivedTensoring`.

`HasTorAmplitudeCanonical`, `HasFiniteTorDimensionCanonical` (some interval of amplitude, `hasFiniteTorDimensionCanonical_iff_exists_hasTorAmplitudeCanonical`) and `HasTorDimensionLECanonical` are the notions of Tag 0652 at this certificate; `hasTorAmplitudeIn_canonical_iff` and `hasTorAmplitudeIn_canonicalCertified_iff` identify them with the amplitude of the corresponding derived tensoring data.

`hasTorAmplitudeCanonical_iff_hasFlatRepresentative`: amplitude in `[a, b]` holds iff `K` is represented by a complex of flat modules in degrees `[a, b]`. For `d : ℕ`, `hasTorDimensionLECanonical_iff_hasFlatRepresentative` gives Tor dimension `≤ d` iff `M[0]` has a flat representative in degrees `[-d, 0]`, and amplitude `[0, 0]` of `M[0]` iff `M` is flat.

The comparison tensors with the augmentation of a chosen bounded above projective, hence K-flat, resolution of `M[0]`; it is invertible on K-flat complexes, which gives the universal property. The flat-representative results specialize general theorems for certified tensorings.

The module docstring also announces flat base change of the Tor dimension bound, faithfully flat descent of Tor amplitude and finite Tor dimension of a module, which are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0654](https://stacks.math.columbia.edu/tag/0654) | `hasTorAmplitudeCanonical_iff_hasFlatRepresentative` |  |
| [066F](https://stacks.math.columbia.edu/tag/066F) | `hasTorDimensionLECanonical_iff_hasFlatRepresentative` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 5.1 | `hasTorAmplitudeCanonical_iff_hasFlatRepresentative` | affine case |
| SGA | 4 XVII 4.1.9 | `hasTorAmplitudeCanonical_iff_hasFlatRepresentative` | over a ring, (i)<=>(iii) |
| SGA | 4 XVII 4.1.9 | `hasTorDimensionLECanonical_iff_hasFlatRepresentative` | module over a ring |
| SGA | 6 I 5.4 | `hasTorDimensionLECanonical_iff_hasFlatRepresentative` | commutative ring |
| SGA | 6 I 5.1 | `hasTorDimensionLECanonical_iff_hasFlatRepresentative` | module over a ring |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/CanonicalCertificate.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 25 are kept. The 3 left out are not needed by the results for which the extract is made: `StacksDraft.TorAmplitude.ModuleHasFiniteTorDimensionCanonical`, `StacksDraft.TorAmplitude.hasTorAmplitudeCanonical_of_faithfullyFlat`, `StacksDraft.TorAmplitude.hasTorDimensionLECanonical_extendScalars_of_flat`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
