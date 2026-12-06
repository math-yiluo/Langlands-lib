# Nagata property and dimension of a completed local ring

Module `StacksFrontier.AlgebraicGeometry.Variety.DeltaInvariant.Completion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian local ring A, the completion at its maximal ideal is Nagata in this library's sense `StacksIsNagataRing` (`IsLocalRing.isNagataRing_adicCompletion_maximalIdeal`), and its Krull dimension equals that of A (`IsLocalRing.ringKrullDim_adicCompletion_maximalIdeal`). The first follows from the library's result that a Noetherian local ring precomplete for its maximal ideal is Nagata; the second is the root-namespace statement on dimension of the completion, read backwards. The module docstring also announces that the completion of a reduced one-dimensional Nagata local ring is reduced; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0C3V](https://stacks.math.columbia.edu/tag/0C3V) | `isNagataRing_adicCompletion_maximalIdeal` | completion_properties |
| [0C3V](https://stacks.math.columbia.edu/tag/0C3V) | `ringKrullDim_adicCompletion_maximalIdeal` | completion_properties |
| [0C3V](https://stacks.math.columbia.edu/tag/0C3V) | `AdicCompletion.isLocalRing_of_fg` | completion_properties |
| [0C1R](https://stacks.math.columbia.edu/tag/0C1R) | `AdicCompletion.isNoetherianRing` | completed_local_ring |
| [0C1R](https://stacks.math.columbia.edu/tag/0C1R) | `AdicCompletion.isLocalRing_of_fg` | completed_local_ring |
| [0C1R](https://stacks.math.columbia.edu/tag/0C1R) | `AdicCompletion.isAdicComplete_of_fg` | completed_local_ring |
| [0C1R](https://stacks.math.columbia.edu/tag/0C1R) | `IsLocalRing.ringKrullDim_adicCompletion_maximalIdeal` | completed_local_ring |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 7.3.19 | `ringKrullDim_adicCompletion_maximalIdeal` | dim(Â) = 1 |
| SGA | 3 VIIB 0.1.1 | `AdicCompletion.isLocalRing_of_fg` | special case |
| SGA | 3 X 4.0 | `AdicCompletion.isLocalRing_of_fg` | partial |
| EGA | IV 8.11.4 | `AdicCompletion.isLocalRing_of_fg` | Â is a local ring |
| EGA | 0 7.2.12 | `AdicCompletion.isAdicComplete_of_fg` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/DeltaInvariant/Completion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `IsLocalRing.isReduced_adicCompletion_maximalIdeal_of_isNagataRing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
