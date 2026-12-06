# Admissible short exact sequences of DG bimodules

Module `StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleAdmissible`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For differential graded algebras A and B over a commutative ring, `DifferentialGraded.Bimodule.GradedHom` between two DG (A,B)-bimodules is a degree-preserving right B-module map commuting with the homogeneous left A-actions. It need not commute with the differentials. `Hom.toGradedHom` forgets that condition from a DG bimodule homomorphism.

`DifferentialGraded.Bimodule.IsAdmissibleShortExact` for two DG bimodule maps records injectivity of the first map, surjectivity of the second, equality of the first range and second kernel, and a graded bimodule retraction and section for the two maps, respectively. Both splittings are required, as existence statements; neither needs to commute with the differentials.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Endomorphism/BimoduleAdmissible.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
