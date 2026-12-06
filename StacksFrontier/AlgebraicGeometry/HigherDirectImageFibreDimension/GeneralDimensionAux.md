# Cohomological bounds for quotients supported on thickened fibres

Module `StacksFrontier.AlgebraicGeometry.HigherDirectImageFibreDimension.GeneralDimensionAux`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The declarations live in the namespace `Stacks.AlgebraicGeometry.FibreDimension`. Schemes are in `Scheme.{u}`, `d p : ℕ` with `d < p`, and cohomology is `Hgroup X.ringCatSheaf ⊤ p F`, the abelian group `Hᵖ(X, F)`.

`isZero_hgroup_of_topologicalKrullDim_le`: on a Noetherian scheme `X` with `topologicalKrullDim X ≤ d`, `Hᵖ(X, F) = 0` for every `F : X.Modules`, with no quasi-coherence assumed. It is Grothendieck vanishing for the underlying abelian sheaf, through the comparison of module and abelian cohomology.

`isZero_hgroup_idealPowerQuotient`: for a quasi-coherent ideal sheaf `J` (`J : X.IdealSheafData`), quasi-coherent `F` and `n : ℕ`, if the closed subscheme `(J ^ n).subscheme` is Noetherian of dimension at most `d`, then `Hᵖ(X, F / Jⁿ F) = 0`. The quotient is the direct image of its restriction to that subscheme, and cohomology does not change along a closed immersion.

`topologicalKrullDim_le_of_isInducing_of_range_subset`: an inducing map `g : Y → X` with range in `S` gives `topologicalKrullDim Y ≤ topologicalKrullDim S`. `isNoetherian_of_isClosedImmersion`: the source of a closed immersion into a Noetherian scheme is Noetherian.

Now let `A : Type u`, `f : X ⟶ Spec A`, `𝔪` a maximal ideal of `A` and `y` the point with `y.asIdeal = 𝔪`. `support_pow_baseIdealSheaf_subset`: the support of `𝔪ⁿ 𝒪_X` lies in `f⁻¹{y}`. `topologicalKrullDim_subscheme_pow_baseIdealSheaf_le`: the closed subscheme cut out by `𝔪ⁿ 𝒪_X` has dimension at most that of `f.fiber y`.

`isZero_hgroup_idealPowerQuotient_baseIdealSheaf`: if moreover `X` is Noetherian, `F` is quasi-coherent and `topologicalKrullDim (f.fiber y) ≤ d`, then `Hᵖ(X, F / 𝔪ⁿ F) = 0` for every `n`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HigherDirectImageFibreDimension/GeneralDimensionAux.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
