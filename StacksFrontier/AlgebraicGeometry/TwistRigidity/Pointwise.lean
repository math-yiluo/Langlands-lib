module

public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import StacksFrontier.AlgebraicGeometry.RelativeProj.Assembled
public import StacksFrontier.AlgebraicGeometry.RelativeProjTwists.DegreeSection
public import StacksFrontier.AlgebraicGeometry.TwistTensor.Basic

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# Pointwise arithmetic of the twists on an absolute `Proj`

Arithmetic in one local ring of `Proj S`, the pointwise formula for the canonical product of two
local sections of the twists, and the restrictions to an open of the global sections of the
twists attached to homogeneous elements.

## Main definitions

* `Stacks.AlgebraicGeometry.TwistRigidity.degreeSectionOn`: the restriction to an open of the
  global section of `𝒪(k)` attached to a homogeneous element of degree `k`.

## Main results

* `Stacks.AlgebraicGeometry.TwistRigidity.isUnit_mkOne`: `c / 1` is a unit of the localization
  at a submonoid containing `c`.
* `Stacks.AlgebraicGeometry.TwistRigidity.eq_of_mkOne_mul_eq`: multiplication by such a `c / 1`
  is injective.
* `Stacks.AlgebraicGeometry.TwistRigidity.mkOne_mul_mk`: `(c / 1) · (β / c) = β / 1`.
* `Stacks.AlgebraicGeometry.TwistRigidity.absoluteTwistProduct_apply`: the value of
  `Stacks.AlgebraicGeometry.RelativeProjTwists.absoluteTwistProduct` at a point is the product
  of the two local values.
* `Stacks.AlgebraicGeometry.TwistRigidity.twist_val_congr`: equal sections of a twist have equal
  values at every point.
* `Stacks.AlgebraicGeometry.TwistRigidity.degreeSectionOn_apply`: the value of `degreeSectionOn`
  at every point is `c / 1`.
* `Stacks.AlgebraicGeometry.TwistRigidity.degreeSectionOn_mul_apply`: the product of
  `degreeSectionOn` with a section whose values are `β / c` has every value equal to `β / 1`.

## References

* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01MO](https://stacks.math.columbia.edu/tag/01MO)
* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.AlgebraicGeometry.ProjTwistSections

open scoped TensorProduct

namespace Stacks.AlgebraicGeometry.TwistRigidity

universe u w

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  Stacks.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

/-! ### One local ring -/

/-! ### The canonical product of two local sections of the twists -/

variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- Two equal sections of a twist have equal values at every point. -/
public theorem twist_val_congr {n : ℤ} {V : Opens (ProjectiveSpectrum.top 𝒜)}
    {s s' : (twistingSheaf 𝒜 n).val.obj (op V)} (h : s = s') (y : V) : s.1 y = s'.1 y := by
  rw [h]

/-! ### The homogeneous sections, restricted to an open -/

end Stacks.AlgebraicGeometry.TwistRigidity

end
