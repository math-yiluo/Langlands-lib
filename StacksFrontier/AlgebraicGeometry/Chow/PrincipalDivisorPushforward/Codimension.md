# Relative dimension of a codimension-one point

Module `StacksFrontier.AlgebraicGeometry.Chow.PrincipalDivisorPushforward.Codimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C = (S, δ)` be a Chow situation and `p : X → S` a locally finite-type morphism with X integral and `dim_δX = n` finite, for `n ∈ ℤ`. If `x ∈ X` has coheight one in the specialization order, `Stacks.Chow.relativeDimension_eq_sub_one_of_coheight_eq_one` gives relative dimension `n − 1` at x. The closure of x has `δ`-dimension `n − 1` by the coheight-one formula, and x is its generic point, where that dimension is the relative dimension. The converse, which the module docstring also lists, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/PrincipalDivisorPushforward/Codimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Chow.deltaDimensionFunction_genericPoint`, `Stacks.Chow.relativeDimension_eq_sub_one_iff_coheight_eq_one`, `Stacks.Chow.relativeDimension_le_sub_one_of_ne_genericPoint`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
