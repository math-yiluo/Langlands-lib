# Finite locally free morphisms

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsFiniteLocallyFree f` (Tag 02KA) is the proposition-valued class asserting that f is affine and that the direct image of the structure sheaf is finite locally free as a module sheaf on the target. `isFiniteLocallyFree_iff` unfolds the two fields. The module-sheaf condition uses the target’s Zariski site. Despite the module comment, this file supplies no specified-rank variant.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02KA](https://stacks.math.columbia.edu/tag/02KA) | `IsFiniteLocallyFree` | finite locally free |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 I 4.10 | `IsFiniteLocallyFree` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFreeOfRank.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 5 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Morphisms.IsFiniteLocallyFreeOfRank`, `Stacks.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree`, `Stacks.Morphisms.IsFiniteLocallyFreeOfRank.mk`, `Stacks.Morphisms.IsFiniteLocallyFreeOfRank.toIsAffineHom`, `Stacks.Morphisms.IsFiniteLocallyFreeOfRank.toIsFiniteLocallyFreeOfRank`, `Stacks.Morphisms.isFiniteLocallyFreeOfRank_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
