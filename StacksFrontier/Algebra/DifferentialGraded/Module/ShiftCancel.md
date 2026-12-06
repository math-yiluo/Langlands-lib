# Canceling a shift of differential graded modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.ShiftCancel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`DifferentialGradedModule.Hom.unshift` turns a map between two k-shifts into a map between the original differential graded modules, keeping its underlying linear map. Reindexing degrees back by k gives preservation of grading. The shifted chain-map equation has the same invertible parity factor on both sides, which cancels.

The isomorphism `DifferentialGradedModule.shiftShiftNegIso` identifies shifting by −k and then by k with the original module. On the underlying module its components are the identity: the degree translations add to zero and the two signs multiply to one. It is given for each M separately; no naturality in M is stated.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/ShiftCancel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
