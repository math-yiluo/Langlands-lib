# A principal open on a trivialization of an invertible module

Module `StacksFrontier.AlgebraicGeometry.AffineNonvanishing.Sum`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let u,w be global sections of an invertible module on X, and T an open contained in the nonvanishing open X_w. If a function h on T satisfies u|T = h·w|T, `mem_basicOpen_iff_of_smul_eq` states that h is a unit in the stalk at a point of T exactly when u is nonvanishing there. The germ of w generates the invertible stalk, and restricting a section to T does not change its germ (`germ_eval_sectionsOfTop`). Consequently `basicOpen_eq_inf_nonvanishingOpen_of_smul_eq` identifies D(h) with X_u ∩ T. The module docstring announces results on the nonvanishing locus of a sum of two sections, among them its affineness when X_u and X_v are affine; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineNonvanishing/Sum.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.isAffineOpen_nonvanishingOpen_add`, `Stacks.SheafOfModules.eval_sectionsOfTop_add`, `Stacks.SheafOfModules.mem_nonvanishingLocus_sectionsOfTop_add`, `Stacks.SheafOfModules.nonvanishingLocus_sectionsOfTop_add_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
