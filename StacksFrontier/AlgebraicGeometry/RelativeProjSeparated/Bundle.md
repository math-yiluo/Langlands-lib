# Separatedness of a projective bundle projection

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSeparated.Bundle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let E be a module sheaf on a scheme X and assume `Stacks.SymGraded.IsQuasicoherentPieces E` for the homogeneous pieces of its symmetric algebra. `Stacks.SymGraded.isSeparated_schemeProjectiveBundleToBase` proves that the projection of the resulting projective bundle `Proj_X(Sym (E)) → X` is separated. It specializes the separatedness theorem for the structure morphism of relative Proj to these bundle data. The theorem keeps the hypothesis on the pieces. The module docstring also announces that sections of the projective bundle are closed immersions, and the unconditional versions over an affine base; these results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSeparated/Bundle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SymGraded.isClosedImmersion_section_qcohProjectiveBundle`, `Stacks.SymGraded.isClosedImmersion_section_schemeProjectiveBundle`, `Stacks.SymGraded.isSeparated_qcohProjectiveBundleToBase`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
