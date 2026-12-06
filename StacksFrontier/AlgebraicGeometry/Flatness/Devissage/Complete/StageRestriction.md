# Shrinking and restricting a single stage of a dévissage

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.StageRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Restricting one stage of a complete dévissage to principal opens, so that the result is a standard restriction of the stage (`StageIsStandardRestriction`).

- `OneStepDevissage.ShrinkingOpens D x y S' X'`: principal opens `S'` of the base, `X'` of the source, `Z'` of the closed subscheme and `Y'` of the smooth scheme, with the global functions cutting them out, such that `f x ∈ S'`, `x ∈ X'`, `y ∈ Y'`, `X' ≤ f⁻¹(S')`, `Y' ≤ g⁻¹(S')`, `Z' = i⁻¹(X') = π⁻¹(Y')`, and every point of `S'` is the image of a point of `Y'`. `ShrinkingOpens.restrict` passes to a smaller principal open of the base containing `f x`, cutting the other opens down by its inverse images.
- `exists_shrinkingOpens_smooth`: for a one-step dévissage at `x`, every principal open `W` containing the distinguished point `y` of the smooth scheme is, cut down to a principal open `S'` of the base, the open `Y'` of some `ShrinkingOpens` (a form of Stacks 05HA (2)). `exists_shrinkingOpens_smooth_inside` also keeps `X'` inside a principal neighbourhood `U₀` of `x`, given that `π⁻¹(W) ≤ i⁻¹(U₀)`. `exists_shrinkingOpens_source` gives, for an open `U ∋ x`, a principal neighbourhood `V` of `y` such that every principal neighbourhood of `y` inside `V` occurs in this way with `X' ≤ U`. The base open is taken inside the image of `W`, open because a smooth morphism is open.
- `exists_stageIsStandardRestriction_of_shrinkingOpens` and `exists_stageIsStandardRestriction_of_standardShrinking`: from such opens, or from a standard shrinking whose closed open is the inverse image of its smooth open, and a module on `X'` isomorphic to the restriction of `F`, a pointed stage over `S'` that is a standard restriction of the given pointed stage, with cartesian square of finite morphisms.
- `cokernelIsoOfStageIsStandardRestriction`: when that square is cartesian, the cokernel of the restricted stage is the restriction of the original cokernel; so a zero cokernel stays zero (`isZero_coker_of_stageIsStandardRestriction`).
- `map_fiberι_genericPoint_of_isOpenImmersion`: in a commuting square of open immersions over a morphism with geometrically irreducible fibres, generic points of corresponding fibres correspond; this keeps the free-module map invertible over the generic point of the distinguished fibre.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/StageRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
