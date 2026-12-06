# A proper immersion is a closed immersion

Module `StacksFrontier.AlgebraicGeometry.Topologies.Ph.ChowConsumption`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.isClosedImmersion_of_isImmersion_of_isProper` proves that a scheme morphism that is both an immersion and proper is a closed immersion. Properness makes the map closed, so its range is closed; the preimmersion underlying the immersion then satisfies the closed-immersion criterion. The module docstring also announces base change of projective space and the form of Chow's lemma used for Tag 0DBF, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Topologies/Ph/ChowConsumption.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ProjectiveSpace.baseChangeMap`, `AlgebraicGeometry.ProjectiveSpace.baseChangeMap_over`, `AlgebraicGeometry.ProjectiveSpace.isOpenImmersion_baseChangeMap`, `AlgebraicGeometry.ProjectiveSpace.range_baseChangeMap`, `AlgebraicGeometry.exists_isClosedImmersion_projectiveSpace_of_hasChowModification`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
