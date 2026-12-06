# Graded dimensions from exceptional-curve degrees

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.GradedDimensions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a rational singularity situation (Tag 0B4W) with base A and exceptional curve E, `BlowUpDualizing.invertibleCurveDegree_curveTwistSheaf` states that the degree of 𝒪_E(n) is dim_κ(𝔪ⁿ/𝔪ⁿ⁺¹) − 1 for n ≥ 0. This uses cohomological vanishing and the identification of global sections of the twist with the graded piece (clauses of Tag 0B63). By `BlowUpDualizing.invertibleCurveDegree_curveTwistSheaf_eq_nsmul`, tensoring by the first twist adds its degree, so the degree of 𝒪_E(n) is n times the degree of 𝒪_E(1); `curveDegree_congr_module` is the auxiliary statement that lets two equal modules be exchanged inside a degree. The two degree statements take properness of E over the residue field as an instance argument.

`BlowUpDualizing.finrank_gradedPiece_eq`: dim_κ(𝔪ⁿ/𝔪ⁿ⁺¹) = n(e − 1) + 1, where e is the cotangent dimension, with no further hypothesis. `BlowUpDualizing.finrank_gradedPiece_eq_two_mul_add_one` gives 2n + 1 under the hypothesis e = 3, while `BlowUpDualizing.two_mul_add_one_le_finrank_gradedPiece` gives the lower bound 2n + 1 for A not regular.

The module docstring also announces the quadratic relation and the case I / case II dichotomy under the hypothesis e = 3; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/GradedDimensions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.BlowUpDualizing.exists_generators_and_quadraticRelation_of_finrank`, `AlgebraicGeometry.BlowUpDualizing.exists_sq_eq_cubicExpansion_or_not_isScalarSqLinear_of_finrank`.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
