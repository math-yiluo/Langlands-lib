# Tor amplitude and Tor dimension

Module `StacksFrontier.Homology.TorAmplitude.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, this file defines Tor amplitude and Tor dimension by testing a derived object against modules placed in cohomological degree zero.

- `HasTorAmplitude` in [a, b] means that for every R-module M, the cohomology of K ⊗ᴸ M[0] is zero in every degree outside [a, b]. `HasFiniteTorDimension` asks for some integer interval of Tor amplitude.
- `HasTorDimensionLE` for a module M and integer d tests M[0] in [−d, 0]. `ModuleHasFiniteTorDimension` asks that M[0] have finite Tor dimension.
- `tensorModuleRight` is the additive functor sending N to N ⊗ M. `BoundedAbove` requires the terms of a cochain complex to vanish above some integer.
- `CertifiedDerivedTensoring` bundles a bifunctor on the derived category with the maps `comparison` and the proofs `isLeftDerived`. Its `CertifiedDerivedTensoring.HasTorAmplitudeIn` unfolds to `HasTorAmplitude` at these fields.

The predicates are relative to supplied tensoring data. The comparison at each module M and its derivation property, named `_isLeftDerived` in `HasTorAmplitude`, certify that the slice with second argument M[0] is the total left-derived functor of termwise tensoring by M. The certificate is specific to the library, and the ring and module universes are independent.

The four predicates follow parts (1)–(4) of Tag 0652. References are SGA 4½ Rapport 4.5, SGA 6 I 5.2, SGA 5 I 1.10, and SGA 4 XVII 4.1.9.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0652](https://stacks.math.columbia.edu/tag/0652) | `HasTorAmplitude` | (1) |
| [0652](https://stacks.math.columbia.edu/tag/0652) | `HasFiniteTorDimension` | (2) |
| [0652](https://stacks.math.columbia.edu/tag/0652) | `HasTorDimensionLE` | (3) |
| [0652](https://stacks.math.columbia.edu/tag/0652) | `ModuleHasFiniteTorDimension` | (4) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Rapport 4.5 | `HasTorAmplitude` | tor-dimension ≤ r |
| SGA | 6 I 5.2 | `HasTorAmplitude` | Tor-amp(F) ⊂ [m,n] |
| SGA | 4½ Rapport 4.5 | `HasFiniteTorDimension` | finite tor dimension |
| SGA | 5 I 1.10 | `HasFiniteTorDimension` | affine case (torf) |
| SGA | 6 I 5.2 | `HasFiniteTorDimension` | finite flat amplitude |
| SGA | 4 XVII 4.1.9 | `HasTorDimensionLE` | module over a ring |
| SGA | 4½ Rapport 4.5 | `HasTorDimensionLE` | module case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 14 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.TorAmplitude.CertifiedDerivedTensoring.hasTorAmplitudeIn_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 7 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
