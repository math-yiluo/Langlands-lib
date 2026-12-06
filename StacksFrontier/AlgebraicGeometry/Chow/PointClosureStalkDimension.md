# Values of a dimension function under a closed embedding

Module `StacksFrontier.AlgebraicGeometry.Chow.PointClosureStalkDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `e : Y → X` be a closed embedding of topological spaces and d a dimension function on X. `Stacks.Chow.pullbackDimensionFunctionOfClosedEmbedding_apply` says that `pullbackDimensionFunctionClosed` applied to d takes the value `d(e(y))` at every `y ∈ Y`. It holds by definition of the pulled-back function, which is defined in an imported file.

The module docstring announces that the drop of relative dimension along a specialization is the dimension of a stalk of the point closure, with related results; none of them is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/PointClosureStalkDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.Chow.genericPoint_subscheme_vanishingIdeal_closure_singleton`, `Stacks.Chow.map_vanishingIdeal_closure_singleton`, `Stacks.Chow.relativeDimension_sub_eq_of_ringKrullDim_pointClosureStalk_eq`, `Stacks.Chow.relativeDimension_sub_eq_one_of_isImmediateSpecialization`, `Stacks.Chow.relativeDimension_sub_eq_two_of_isImmediateSpecialization`, `Stacks.Chow.ringKrullDim_pointClosureStalk_eq_one_of_isImmediateSpecialization`, `Stacks.Chow.ringKrullDim_stalk_eq_dimensionFunction_sub_genericPoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
