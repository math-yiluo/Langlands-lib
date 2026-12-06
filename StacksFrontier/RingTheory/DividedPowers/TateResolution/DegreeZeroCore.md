# Divided powers concentrated in degree zero

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.DegreeZeroCore`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative R-algebra P, the grading `degreeZeroGrade R P` has P in degree zero and ⊥ in every positive degree. The file makes it a graded algebra, each element placed in degree zero (`degreeZeroDecompose`), and shows it is strictly graded commutative (`IsStrictlyGradedComm`); its positive even part is zero (`positiveEvenPart_degreeZeroGrade`). `degreeZeroDividedPowers` is a `DividedPowerStructure` on it with operation `degreeZeroDpow n x`, equal to 1 if n = 0 and x = 0 and to 0 otherwise; each axiom either concerns only the element 0 or is the vanishing outside the positive even part.

The module docstring also lists that the even part is everything and that this divided power structure is the only one; the file does not contain these results.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/DegreeZeroCore.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 23 are kept. The 3 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.degreeZeroDividedPowers_unique`, `DividedPowers.TateResolution.evenPart_degreeZeroGrade`, `DividedPowers.TateResolution.mem_positiveEvenPart_degreeZeroGrade_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
