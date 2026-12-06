# Recognizing points of the ratio locus in Proj

Module `StacksFrontier.AlgebraicGeometry.GoodOpenClose.Pointwise`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a point x of Proj S and a section of 𝒪(a) near x, `Stacks.AlgebraicGeometry.GoodOpenClose.exists_localization_mk_of_mem` expresses its value as f/g with g homogeneous of degree n and outside the prime x, and f of degree n+a in the integer grading. If one such value from 𝒪(d), d ≥ 0, multiplied by a value from 𝒪(b) is a unit in the localization at the homogeneous prime, `mem_ratioLocus_of_isUnit_mul` shows x lies in the ratio locus, the union of the standard opens D₊(fg) with f, g homogeneous and deg f = deg g + d. The product numerator is outside the prime, so f and g furnish the required pair. `mem_ratioLocus_of_isUnit_sum` and `mem_ratioLocus_of_sum_eq_one` give the finite-sum versions, since a unit sum in a local ring has a unit summand. No condition on the second twist b is required.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodOpenClose/Pointwise.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
