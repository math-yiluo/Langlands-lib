# Normalized blowup descent with normal completion

Module `StacksFrontier.AlgebraicGeometry.Normalization.NormalizedBlowUpDescentExtra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian local domain whose maximal-ideal adic completion `Â` is normal. For `Y ⟶ Spec Â` reached by a finite sequence of normalized blowups at closed points (`NormalizedBlowUpSeq`), `exists_normalizedBlowUpSeqDescent_of_adicCompletion_unconditional` gives a proper `X ⟶ Spec A` and a map `Y ⟶ X` with `NormalizedBlowUpSeqDescent`: a sequence of normalized blowups over `Spec A` with stagewise cartesian comparisons to one over `Spec Â` with top stage `Y`. The completion is Nagata by the theorem for a complete Noetherian local ring (`StacksIsNagataRing.of_isPrecomplete_maximalIdeal`), so `exists_normalizedBlowUpSeqDescent_of_adicCompletion`, which requires a Nagata completion, applies. Normality of the completion and the existence of an upper sequence remain hypotheses. The module docstring also announces a stagewise descent of a sequence given as data (Tag 0BGA); that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Normalization/NormalizedBlowUpDescentExtra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_normalizedBlowUpTowerDescent_of_adicCompletion_unconditional`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
