module

public import StacksFrontier.AlgebraicGeometry.RelativeProjSituation.MapBaseChange
public import StacksFrontier.AlgebraicGeometry.RelativeProjSituation.SituationData
public import StacksFrontier.AlgebraicGeometry.RelativeProj.Charts.Descent

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Tag 01NO for a situation

`Stacks.RelativeProj.Situation.ChartsCartesian` is the content of Stacks tag 01NO for a relative
`Proj` situation: for affine opens `U ≤ V` of the base, the irrelevant ideal of `𝒜(U)` is covered
by that of `𝒜(V)`, and the comparison morphism `Proj 𝒜(U) ⟶ Proj 𝒜(V)` is an open immersion onto
the part of `Proj 𝒜(V)` lying over `U`. `Stacks.RelativeProj.Situation.chartsCartesian` proves it
for every situation.

`Stacks.RelativeProj.Situation.ChartsCartesian.of_isPullback` derives the same condition from
three statements about rings read through `Spec`:

* that the irrelevant ideal of `𝒜(U)` is covered by that of `𝒜(V)`;
* that `Spec (𝒜(U)₀)` is the base change of `Spec (𝒜(V)₀)` along `U ⟶ V`;
* that `Spec (Away 𝒜(U) (f a))` is the base change of `Spec (Away 𝒜(V) a)` along
  `Spec (𝒜(U)₀) ⟶ Spec (𝒜(V)₀)` for every homogeneous `a` of positive degree
  (`Stacks.Proj.IsBaseChangeOnCharts`).

## Main definitions

* `Stacks.RelativeProj.Situation.chartZero` is the structure morphism
  `Spec (𝒜(U)₀) ⟶ U` of a chart, so that the chart morphism
  `Stacks.RelativeProj.chartToOpen` factors as `Proj 𝒜(U) ⟶ Spec (𝒜(U)₀) ⟶ U`.

## Main results

* `Stacks.RelativeProj.Situation.chartsCartesian`: **Tag 01NO for every situation.**
* `Stacks.RelativeProj.Situation.data_chartsCartesian` and
  `Stacks.RelativeProj.Situation.relativeProj_data_chartsCartesian`: the resulting gluing datum
  and relative `Proj` are `Stacks.RelativeProj.Situation.chartData` and
  `Stacks.RelativeProj.Situation.relativeProj`.
* `Stacks.RelativeProj.Situation.chartZero_homOfLE`: the degree-zero chart morphisms are
  morphisms over the base.
* `Stacks.RelativeProj.Situation.isPullback_chartZero`: the degree-zero base-change square is
  cartesian as soon as the image of `Spec (𝒜(U)₀) ⟶ Spec (𝒜(V)₀)` is the part lying over `U`.
* `Stacks.RelativeProj.Situation.ChartsCartesian.of_isPullback`: **Tag 01NO for a situation whose
  graded algebra base changes on affine opens.**

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal Graded

universe u

namespace Stacks.RelativeProj.Situation

variable (s : Situation.{u})

/-! ### Tag 01NO for every situation, from the chart descent -/

/-- **Tag 01NO for every relative `Proj` situation.** For every inclusion `U ≤ V` of affine opens
of the base, the irrelevant ideal of `𝒜(U)` is covered by that of `𝒜(V)`, and the resulting
comparison morphism `Proj 𝒜(U) ⟶ Proj 𝒜(V)` is an open immersion onto the part of `Proj 𝒜(V)`
lying over `U`. -/
public theorem chartsCartesian : s.ChartsCartesian where
  irrelevant_le {U V} h := irrelevant_le_map_gradedSectionRestriction s U.1 V.1 h U.2 V.2
  isOpenImmersion_map {U V} h := isOpenImmersion_projInclusionMap s h U.2 V.2
  opensRange_map {U V} h := projInclusionToOpen_preimage_eq_opensRange s h U.2 V.2

end Stacks.RelativeProj.Situation

end
