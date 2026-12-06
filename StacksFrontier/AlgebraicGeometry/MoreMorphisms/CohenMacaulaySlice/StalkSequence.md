# Lifting regular sequences from a fibre

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.StalkSequence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A family in the source stalk whose images form a regular sequence in the fibre stalk is regular in the quotient of the source stalk by the extended maximal ideal of the base stalk (`Stacks.AlgebraicGeometry.isRegular_quotient_stalk_of_isRegular_fiber`). This uses the canonical description of the fibre local ring by that quotient.

If the morphism is locally of finite presentation and flat at the point, the local algebra criterion then makes the sequence regular in the source stalk, and the quotient by each initial segment is flat over the base stalk (`isRegular_and_flatQuotients_of_isRegular_quotient_stalk`, and, starting from the fibre, `isRegular_stalk_and_flatQuotients_of_isRegular_fiber`). The result is stalkwise and does not itself choose a neighborhood.

References: Stacks Project, Tag 06LI, Tag 0470 and Tag 05I8.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/StalkSequence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
