# Blowing up a stage of a rational double point resolution

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.StageBlowUp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A stage (`IsRationalDoublePointStage`) is locally Noetherian and normal, has dimension at most two and has finitely many singular points, each with local ring isomorphic to that of a rational double point situation. The measure `stageMeasure` records the completion classes of the singular stalks with multiplicity.

Blowing up a singular point, which is closed (`isClosed_of_mem_singularLocus`), preserves these stage conditions and makes the measure decrease (`IsRationalDoublePointStage.blowUp_of_mem_singularLocus`). Away from the centre the blowup is an isomorphism, so the old singular stalks there persist unchanged. Over the centre the stalks are those of the blowup of the spectrum of the centre's local ring in its maximal ideal (`exists_stalk_cases_blowUp`), whose singular locus is finite (`RationalDoublePointSituation.finite_singularLocus_blowUp`, by comparison with the blowup of the completion). In the measure this replaces the centre's class by a finite collection of predecessor classes for `blowUpSingularRel`. The dimension bound is checked on the stalks, by `topologicalKrullDim_le_of_forall_ringKrullDim_stalk_le`: a bound on the dimensions of all local rings bounds the dimension of the scheme.

`exists_singularPointBlowupChain_isRegular_of_forall_acc` combines this single-step result with well-founded induction to construct a chain ending in a regular scheme. It assumes accessibility of the completion class of every rational double point situation; it does not prove that assumption.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.1.4 | `topologicalKrullDim_le_of_forall_ringKrullDim_stalk_le` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/StageBlowUp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
