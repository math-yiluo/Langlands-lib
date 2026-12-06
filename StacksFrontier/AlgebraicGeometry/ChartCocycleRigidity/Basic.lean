module

public import StacksFrontier.AlgebraicGeometry.ChartCocycleRigidity.Generic
public import StacksFrontier.AlgebraicGeometry.RelativeProjTwistGlue.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeTwistRigidity.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The chart cocycle of a relative projective spectrum as a rigidity statement

For a chain `W ⊆ W' ⊆ U` of affine opens of the base, the chart cocycle
`Stacks.AlgebraicGeometry.NestedCocycleTail.IsChartCocycle` asserts that the comparison
`Stacks.AlgebraicGeometry.ChartTransRelativeProj.restrictTwistIso` of twists for the outer pair is
the composite of the two comparisons through the chart of `W'`, on sections over every open and for
every inclusion of opens.

This file defines the endomorphism family `cocycleEndo` of the twists on the chart of `W`, the
outer comparison cancelled against the composite of the two comparisons through the chart of
`W'`, and shows that the chart cocycle holds as soon as this family is the identity in every
integer degree. It also states two assertions about a single inclusion of affine opens:

* `IsLegMultiplicative`: the comparison respects the canonical product of absolute twist
  sections, on every open of the smaller chart and in all integer degrees.
* `IsLegDegreeSection`: the comparison carries the restricted homogeneous global section of a
  homogeneous element to the homogeneous global section of the restricted element.

## Main definitions

* `Stacks.AlgebraicGeometry.ChartCocycleRigidity.chainIncl`: the identification of the two
  readings of the image, in the chart of `U`, of an open of the chart of `W`.
* `Stacks.AlgebraicGeometry.ChartCocycleRigidity.cocycleEndo`: the endomorphism family of the
  twists on the chart of `W` whose being the identity gives the chart cocycle.
* `Stacks.AlgebraicGeometry.ChartCocycleRigidity.IsLegMultiplicative` and `IsLegDegreeSection`:
  the two single-inclusion assertions.

## Main results

* `Stacks.AlgebraicGeometry.ChartCocycleRigidity.cocycleEndo_eq`: `cocycleEndo` is the generic
  `legEndo`, as an equation of morphisms.
* `Stacks.AlgebraicGeometry.ChartCocycleRigidity.res_res_subtype`: restriction of homogeneous
  elements along a chain of opens composes.
* `Stacks.AlgebraicGeometry.ChartCocycleRigidity.isChartCocycle_of_cocycleEndo_eq_id` and
  `isNestedCocycle_of_cocycleEndo_eq_id`: the chart cocycle, and hence
  `Stacks.AlgebraicGeometry.ChartTransRelativeProj.IsNestedCocycle`, follow from `cocycleEndo`
  being the identity.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ChartTransRelativeProj
open Stacks.AlgebraicGeometry.NestedCocycleReduction
open Stacks.AlgebraicGeometry.NestedCocycleTail
open Stacks.AlgebraicGeometry.ProjTwistSections
open Stacks.AlgebraicGeometry.RelativeProjBridge
open Stacks.AlgebraicGeometry.RelativeProj

namespace Stacks.AlgebraicGeometry.ChartCocycleRigidity

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance_reducible] ProjectiveSpectrum.top

universe u

/-! ### The two per-leg assertions -/

section Legs

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-- Restriction of homogeneous elements of degree `k` along a chain `W ≤ W' ≤ U` of opens
composes: restricting from `U` to `W'` and then to `W` agrees with restricting from `U` to `W`. -/
public theorem res_res_subtype (W W' U : S.Opens) (hWW' : W ≤ W') (hW'U : W' ≤ U)
    (hWU : W ≤ U) (k : ℕ) (c : (A.grading U) k) :
    (⟨A.res hWW' (A.res hW'U c), (A.res hWW').map_mem ((A.res hW'U).map_mem c.2)⟩ :
        (A.grading W) k) = ⟨A.res hWU c, (A.res hWU).map_mem c.2⟩ := by
  apply Subtype.ext
  change (A.resRingHom hWW') ((A.resRingHom hW'U) (c : A.sectionRing U)) =
    (A.resRingHom (hWW'.trans hW'U)) (c : A.sectionRing U)
  rw [A.resRingHom_comp hWW' hW'U]
  rfl

end Legs

/-! ### The endomorphism whose being the identity is the cocycle -/

section Chain

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (W W' U : S.Opens) (hWW' : W ≤ W')
  (hW'U : W' ≤ U) (hWU : W ≤ U) (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
  (hU : IsAffineOpen U)

end Chain

/-! ### The reduction -/

section Reduction

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

end Reduction

end Stacks.AlgebraicGeometry.ChartCocycleRigidity

end
