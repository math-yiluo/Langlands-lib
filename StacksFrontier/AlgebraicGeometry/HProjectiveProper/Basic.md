# Properness of relative projective space

Module `StacksFrontier.AlgebraicGeometry.HProjectiveProper.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The instance `AlgebraicGeometry.projectiveSpaceOver_isProper` states that the structure morphism ℙⁿ_S → S of `projectiveSpaceOver n S` is proper, for every scheme S and every natural number n. It is the properness instance of the construction `StacksProjectiveSpace`, read at `projectiveSpaceOver`. The properness of H-projective morphisms, the non-affineness of H-projective curves and the comparison of the two constructions of relative projective space, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HProjectiveProper/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isProper_of_isClosedImmersion_projectiveSpaceOver`, `AlgebraicGeometry.not_isAffine_of_isCurve_of_isClosedImmersion_projectiveSpaceOver`, `AlgebraicGeometry.projectiveSpaceAtUniverse_eq_projectiveSpaceZ`, `AlgebraicGeometry.projectiveSpaceOver_eq_projectiveSpace`, `AlgebraicGeometry.projectiveSpaceOver_over_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
