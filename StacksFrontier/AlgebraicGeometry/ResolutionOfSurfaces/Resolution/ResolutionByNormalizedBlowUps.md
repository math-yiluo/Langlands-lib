# Descending a normalized blowup resolution from completion

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.ResolutionByNormalizedBlowUps`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a Noetherian normal local domain whose maximal-ideal completion is normal and Nagata. If the spectrum of the completion has a resolution by normalized blowups, then Spec A has one (`AlgebraicGeometry.hasResolutionByNormalizedBlowUps_of_adicCompletion`). The proof descends the sequence of blowups, checks properness of every stage of the descended sequence (being locally of finite type is descended along the faithfully flat completion), and transfers regularity from the base change. Normality of A allows the descended sequence to be read as a chain starting with normalization.

This proves descent of an already given normalized blowup resolution. It does not produce that resolution of the completion from an ordinary resolution of Spec A.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 8.11.4 | `surjective_flat_quasiCompact_specMapAdicCompletion` | partial |
| SGA | 1 IV 3.2 | `surjective_flat_quasiCompact_specMapAdicCompletion` | special case |
| EGA | IV 7.9.6 | `hasResolutionByNormalizedBlowUps_of_adicCompletion` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Resolution/ResolutionByNormalizedBlowUps.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
