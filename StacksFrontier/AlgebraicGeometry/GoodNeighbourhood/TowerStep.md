# Detecting a nonzero cut on an integral open

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.TowerStep`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `q : Y ⟶ S` with S normal and its point set a subsingleton, let I be an ideal sheaf on Y and g a section of an invertible sheaf. Suppose that at `z ∈ Y`, `V(I)` is smooth of relative dimension `r + 1` and `V(I) ∩ Z(g)` is smooth of relative dimension r. The theorem `AlgebraicGeometry.GoodNeighbourhood.exists_isIntegral_ne_zero_of_subschemeSmoothAt` finds an integral open of `V(I)` containing the point over z on which the pullback of g is not the zero section. The section may still vanish at that point.

`exists_isIntegral_opens_of_isNormal` applies to the smooth neighbourhood, which is normal and locally Noetherian, using its decomposition into open integral components ([Stacks Project, Tag 0357](https://stacks.math.columbia.edu/tag/0357)). On the integral open thus obtained, a zero pullback would give a topological embedding into the intersection, forcing the local dimension `r + 1` to be at most r. The local dimensions used in this argument come from `exists_topologicalKrullDimAt_eq_of_subschemeSmoothAt`, which combines invariance under restriction to an open with `topologicalKrullDimAt_fiber_eq_of_subsingleton`, the identification of local fibre dimension with local dimension of the source over a one-point base.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/TowerStep.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
