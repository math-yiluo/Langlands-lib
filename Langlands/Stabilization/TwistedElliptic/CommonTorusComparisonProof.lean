import Langlands.Stabilization.TwistedElliptic.EndoscopicSpaceSteps
import Langlands.Stabilization.TwistedElliptic.WeylComparisonProof

/-! # Comparison on the centre for a common maximal torus -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot

universe u

set_option backward.isDefEq.respectTransparency false

/-- Apply the Weyl comparison to the identity of the common torus. The resulting
conjugation disappears on images of central points. -/
theorem commonTorusComparison : CommonTorusComparisonStatement.{u} := by
  intro F _ _ H K hH hK S i j hi hj hpairs
  have hdisc (σ : Gal F) : discrepancy (S := S) (U := S) (MulEquiv.refl _) σ = 1 := by
    exact MulEquiv.ext fun a => smul_inv_smul σ a
  obtain ⟨e, x, hx⟩ := weylComparison hH hK i j hi hj (MulEquiv.refl _) (Iso.refl _)
    (fun a => atGeom_id a) (fun p => by simp [hpairs])
    (fun σ => by rw [hdisc]; exact one_mem _)
  refine ⟨e, fun y hy => ?_⟩
  have hx' : onPoints e.hom (onPoints e.inv x) = x := by
    rw [← StableIndexCount.onPoints_comp, e.inv_hom_id]
    change x ≫ 𝟙 _ = x
    rw [Category.comp_id]
  have hc := (InnerFormTransport.commute_of_isCentralPoint hy (onPoints e.inv x)).map
    (onPoints e.hom)
  rw [hx'] at hc
  have he : onPoints e.hom (onPoints i y) = x * onPoints j y * x⁻¹ := hx y
  apply mul_left_cancel (a := x)
  rw [← hc.eq, he, inv_mul_cancel_right]

end Langlands.Stabilization.TwistedElliptic
