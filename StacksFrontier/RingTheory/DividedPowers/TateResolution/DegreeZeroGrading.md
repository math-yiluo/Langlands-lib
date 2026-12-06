# The bundled graded divided power algebra in degree zero

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.DegreeZeroGrading`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The definition `degreeZeroDPAlgebra` bundles a commutative algebra with its grading concentrated in degree zero and the divided powers on its zero positive even part. This models the coefficient algebra before any variables of positive degree have been adjoined. A coefficient algebra map into a graded divided power algebra, with image in degree zero, gives `degreeZeroDPHom`. Grading compatibility is the stated image condition and compatibility with divided powers follows from the zero positive even part of the source.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/DegreeZeroGrading.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
