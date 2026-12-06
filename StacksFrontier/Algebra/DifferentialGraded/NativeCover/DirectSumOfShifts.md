# Direct sums of shifts in the native cover presentation

Module `StacksFrontier.Algebra.DifferentialGraded.NativeCover.DirectSumOfShifts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The structures `DifferentialGraded.NativeCover.DGAlgebra` and `DifferentialGraded.NativeCover.DGModule` present the algebra and right module with explicit carriers, gradings and differentials. The base ring, algebra and module universes can be independent. The file defines module homomorphisms (`DGModule.Hom`), homogeneous cocycles (`DGModule.gradedCocycles`), surjectivity on those cocycles (`DGModule.Hom.GradedSurjectiveOnCocycles`), and admissible short exact sequences (`AdmissibleSES`). Admissibility uses splittings after forgetting the differentials but retaining the grading and module action.

A fixed shift `DGModule.shift` reindexes degrees and multiplies the differential by (−1)ᵏ. `IsDirectSumOfShifts` asserts that a module is isomorphic, as a DG module, to a direct sum of shifts A[kᵢ] with index type in a given universe. For a family of shift degrees, `ShiftSum.shiftDG` constructs the module on the direct sum of copies of the algebra. Its action and signed differential are componentwise, and its grading imposes the shifted degree requirement in each component. Decomposing the finitely supported components into their own homogeneous parts gives the internal grading decomposition. `shiftDG_isDirectSumOfShifts` gives the presentation witness; the cover maps are not constructed in this file. The module docstring also lists a notion of admissible monomorphism; it is not defined in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/NativeCover/DirectSumOfShifts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 62 declarations of the source file 60 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGraded.NativeCover.AdmissibleMono`, `DifferentialGraded.NativeCover.DGModule.Hom.onCocycles`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
