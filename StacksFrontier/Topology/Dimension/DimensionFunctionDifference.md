# An immediate first step in a specialization

Module `StacksFrontier.Topology.Dimension.DimensionFunctionDifference`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a dimension function `δ` and `x ⤳ y` a specialization of distinct points. `TopologicalSpace.DimensionFunction.exists_isImmediateSpecialization` produces z with `x ⤳ z` immediate and `z ⤳ y`. If the original specialization is immediate, take `z = y`; otherwise an intermediate point distinct from both endpoints gives a smaller positive integer gap from x, and induction on the gap applies. This assertion uses no sobriety or local Noetherianity. The module docstring announces that two dimension functions on a locally Noetherian sober space differ by a locally constant function (Tag 02IB); the file does not prove it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Dimension/DimensionFunctionDifference.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `TopologicalSpace.DimensionFunction.isLocallyConstant_sub`, `TopologicalSpace.DimensionFunction.sub_eq_of_isImmediateSpecialization`, `TopologicalSpace.DimensionFunction.sub_eq_of_specializes`, `TopologicalSpace.DimensionFunction.sub_eq_of_specializes_aux`, `TopologicalSpace.noetherian_sober_common_specialization`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
