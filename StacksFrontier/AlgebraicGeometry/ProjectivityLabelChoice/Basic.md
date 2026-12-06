# Postcomposition of an immersion with an open immersion

Module `StacksFrontier.AlgebraicGeometry.ProjectivityLabelChoice.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`respectsRight_isOpenImmersion` registers that postcomposing an immersion with an open immersion gives an immersion. It uses that an open immersion is an immersion and that immersions compose. It is the closure property that `AlgebraicGeometry.IsZariskiLocalAtTarget.of_range_subset_iSup` asks for. The module docstring also announces a restatement of Tag 07RM at the H-projective label, its equivalence with part (2) of Tag 087S over a quasi-compact quasi-separated base, and a criterion for immersions from opens covering the range; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectivityLabelChoice/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.ProjectivityLabelChoice.CardStatementAtHProjective`, `Stacks.ProjectivityLabelChoice.HQuasiProjectiveOfQuasiProjectiveQcqs`, `Stacks.ProjectivityLabelChoice.cardStatementAtHProjective_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
