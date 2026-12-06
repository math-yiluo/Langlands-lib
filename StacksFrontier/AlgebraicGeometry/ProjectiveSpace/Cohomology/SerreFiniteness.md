# Finiteness of the cohomology of projective twists

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.SerreFiniteness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R`, `moduleFinite_twistChart_empty` and `moduleFinite_dual_twistChart_empty` prove that the degree-`d` part of `R[T₀, …, Tₙ]` (the chart `twistChart R n d ∅`) and its `R`-linear dual are finite `R`-modules. Both come from the basis `twistChartBasis` of the chart, indexed by the degree-`d` nonnegative exponent vectors, which are finitely many (none for negative `d`); the dual uses the dual basis.

`moduleFinite_twistCohomology_succ` proves `H^q(ℙᵐ⁺¹_R, 𝒪(d))` finite over `R` for every integer `d` and every `q ≥ 0`. Serre's computation reduces the endpoints to those two finite modules, and all other groups to zero. The dimension is positive, and the coefficient ring need not be Noetherian. The module docstring also announces that the two nonvanishing cases are free; those statements are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/SerreFiniteness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpace.Cohomology.moduleFree_dual_twistChart_empty`, `Stacks.ProjectiveSpace.Cohomology.moduleFree_twistChart_empty`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
