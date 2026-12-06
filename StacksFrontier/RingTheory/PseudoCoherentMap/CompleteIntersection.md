# Local complete intersection maps are perfect

Module `StacksFrontier.RingTheory.PseudoCoherentMap.CompleteIntersection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsLocalCompleteIntersection.perfect` shows that a local complete intersection ring map is a perfect ring map. For a quotient by a Koszul-regular sequence, the augmented Koszul complex gives a bounded resolution by finite free modules. The proof checks the perfect-module property after localization where the kernel has Koszul-regular generators and uses a finite principal cover to pass back to the quotient of the polynomial presentation.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07EN](https://stacks.math.columbia.edu/tag/07EN) | `IsLocalCompleteIntersection.perfect` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 1.1.2 | `koszulResolution` | (f), special case |
| SGA | 6 VIII 1.4 | `koszulResolution` | (f), special case |
| SGA | 6 III 1.1.2 | `quotient_isPerfect_of_isKoszulRegular` | special case |
| SGA | 6 III 4.1.1 | `IsLocalCompleteIntersection.perfect` | second part, affine |
| SGA | 6 VIII 1.7 | `IsLocalCompleteIntersection.perfect` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/PseudoCoherentMap/CompleteIntersection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
