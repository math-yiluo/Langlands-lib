# Dimension bounds for closed immersions and finiteness of proper maps

Module `StacksFrontier.AlgebraicGeometry.ClosedSupportFiniteness.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`topologicalKrullDim_le_of_range_subset` bounds the dimension of the source of a closed immersion by the dimension of any subset containing its image. The induced map to that subset is topologically inducing, which gives the inequality.

`isFinite_of_isProper_of_topologicalKrullDim_le_zero` shows that a proper morphism from a scheme of topological Krull dimension at most zero is finite. Every fibre has dimension at most that of the source, so the criterion that a proper morphism with zero-dimensional fibres is finite applies. These results give dimension and finiteness inputs only; the finite dimensionality of cohomology that the module docstring announces is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedSupportFiniteness/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_iso_pushforward`, `AlgebraicGeometry.finiteDimensional_cohomologyOverField_pushforward_of_topologicalKrullDim_le_zero`, `AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_of_exists_pushforward`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
