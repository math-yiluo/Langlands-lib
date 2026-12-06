# Differential graded submodules and graded retractions

Module `StacksFrontier.Algebra.DifferentialGraded.Module.GradedSubmodule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A `DifferentialGradedModule.GradedSub` of a right differential graded A-module is a right submodule closed under homogeneous components and the differential. Restricting the grading, its decomposition and the differential gives `GradedSub.obj`. The inclusions into the ambient module (`GradedSub.ι`, injective by `ι_injective`) and into a larger such submodule (`GradedSub.incl`) preserve the differential; homogeneity in the smaller object is exactly ambient homogeneity (`mem_obj_grading`).

`gradedHomOfRestrict` restricts a base-linear endomorphism that preserves degrees and the right action and carries the specified source submodule into the target one. It gives a graded map, not necessarily a chain map. If it sends the larger submodule into the smaller and fixes the smaller pointwise, its restriction is a graded retraction, proving admissibility of the inclusion by `isAdmissibleMono_incl`.

The module docstring also lists injectivity of `incl` as a result; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/GradedSubmodule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 22 are kept. The 2 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.GradedSub.incl_injective`, `DifferentialGradedModule.GradedSub.mem_restrictScalars`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
