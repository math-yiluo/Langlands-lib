# Completed local rings of a blowup at the maximal ideal

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.BlowUpCompletedLocalRings`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian local ring A, the pullback of its maximal ideal sheaf (`maximalIdealSheaf`) to Spec Â is the maximal ideal sheaf of the completion Â (`comap_maximalIdealSheaf_specMapAdicCompletion`). The blowup at that ideal upstairs is therefore the flat base change of the blowup downstairs.

If the blowup upstairs is normal, `isNormalDomain_adicCompletion_stalk_blowUp_maximalIdeal` proves that the completed local ring of the blowup downstairs at any closed point is a normal domain. Properness puts such a point over the closed point of Spec A. Lift it to the base-changed blowup; the corresponding completed stalks agree by the completion comparison for this pullback. The local ring upstairs is excellent because it is essentially of finite type over a complete Noetherian local ring. Its normality thus ascends to its completion, and the comparison gives normality downstairs. This is a conditional step for Tag 0BG7; the theorem does not independently establish normality of the blowup upstairs.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 7.8.3 | `isExcellent_stalk_spec` | (ii), special case |
| EGA | IV 7.8.3 | `isExcellent_stalk_of_locallyOfFiniteType` | (ii) |
| EGA | IV 7.8.3 | `isNormalRing_adicCompletion_of_isExcellent` | (v), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/BlowUpCompletedLocalRings.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
