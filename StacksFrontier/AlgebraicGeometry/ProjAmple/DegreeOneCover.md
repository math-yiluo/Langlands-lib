# Ampleness of the first twist on a degree-one-covered Proj

Module `StacksFrontier.AlgebraicGeometry.ProjAmple.DegreeOneCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`degreeOneCover_of_forall_exists` packages the hypothesis that each point of Proj lies in the standard open of some degree-one homogeneous element as a cover by all such opens. Under this hypothesis and quasi-compactness of Proj, `isAmple_twistingModule_one` shows that the first twist is ample. The degree-one cover supplies invertibility of the twist and the affine nonvanishing opens for the ampleness criterion. The argument does not require the graded ring to be generated in degree one, and quasi-compactness is assumed. The module docstring also announces that a finite cover by such standard opens makes Proj quasi-compact, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjAmple/DegreeOneCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ProjDegreeOneCover.compactSpace_of_iSup_basicOpen_eq_top`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
