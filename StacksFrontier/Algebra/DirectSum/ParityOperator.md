# The parity endomorphism of a graded module

Module `StacksFrontier.Algebra.DirectSum.ParityOperator`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`DirectSum.gradedProjection` is the linear endomorphism projecting an internally graded module onto a chosen degree. It fixes that degree and kills the others (`gradedProjection_of_mem_same`, `gradedProjection_of_mem_ne`). For an integer grading, `DirectSum.parity` is assembled from the inclusions of all homogeneous pieces weighted by the parity sign of their degrees. It multiplies a degree-n element by (−1)ⁿ (`parity_apply_of_mem`) and preserves its degree (`parity_mem`). The direct sum decomposition also proves that linear maps out of the module agree if they agree on all homogeneous elements (`DirectSum.linearMap_ext_of_mem`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DirectSum/ParityOperator.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
