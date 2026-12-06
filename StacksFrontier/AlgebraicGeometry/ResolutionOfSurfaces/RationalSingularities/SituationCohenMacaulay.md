# Cohen–Macaulayness of a normal local ring of dimension two

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.SituationCohenMacaulay`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isCohenMacaulayLocalRing_of_isNormalRing_of_ringKrullDim_eq_two`: a normal Noetherian local ring of Krull dimension two is Cohen–Macaulay. Normality implies Serre's depth condition S₂, which at the maximal ideal gives depth at least two, and depth is bounded above by dimension. `RationalSingularitySituation.isCohenMacaulayLocalRing` applies this result to the base ring of a rational singularity situation; it uses its normality and dimension, without using any cohomological vanishing.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.8.6 | `isCohenMacaulayLocalRing_of_isNormalRing_of_ringKrullDim_eq_two` | (ii), special case |
| EGA | IV 7.2.10 | `isCohenMacaulayLocalRing_of_isNormalRing_of_ringKrullDim_eq_two` | (i), special case |
| SGA | 2 XI 3.11 | `isCohenMacaulayLocalRing_of_isNormalRing_of_ringKrullDim_eq_two` | (ii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/SituationCohenMacaulay.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
