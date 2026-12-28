import Langlands.Stabilization.TwistedElliptic.TateLevelChange

/-! # Proof that enlarging the splitting field changes the Tate cochain by a coboundary -/

noncomputable section

open _root_.CategoryTheory AlgebraicGeometry NumberField
open scoped TensorProduct MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open Global GroupScheme ClassFieldTheory.Global ClassFieldTheory.Local Global.AdelicFunctoriality
  GroupScheme.TorusPointsTensorGalois StarActionFiniteStage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

attribute [local instance] relativeIdeleClassAction

/-- Enlarging the splitting field changes the inflated Tate cochain by a coboundary. -/
theorem tateCochainEnlarge : TateCochainEnlargeStatement.{u} := by
  intro F _ _ U E _ _ _ _ _ _ _ E' _ _ _ _ _ _ _ _ _ _ hs x a b a' b' hx ha hb ha' hb'
  obtain ⟨v, hv⟩ := normZeroCochain_tower U E E' hs x hx a a' ha ha'
  refine ⟨(Additive.toMul (tensorValue U E' (isSplitTorus_tower U E E' hs) v))⁻¹, fun σ => ?_⟩
  have h := congrArg (tensorValue U E' (isSplitTorus_tower U E E' hs)) (hv (σ.restrictNormal E'))
  rw [map_sub, map_sub, tensorValue_tower, tensorValue_normZero U E hs a b hb,
    tensorValue_normZero U E' (isSplitTorus_tower U E E' hs) a' b' hb',
    tensorValue_rho U E' (isSplitTorus_tower U E E' hs) (σ.restrictNormal E') σ
      (fun e => (AlgEquiv.restrictNormal_commutes σ E' e).symm),
    restrictNormal_restrictNormal_tower E E' σ] at h
  have h3 := congrArg Additive.toMul h
  simp only [toMul_sub, toMul_ofMul] at h3
  rw [div_eq_div_iff_mul_eq_mul] at h3
  rw [inv_inv, smul_inv']
  change _ = Additive.toMul (tensorValue U E' (isSplitTorus_tower U E E' hs) v) * _ *
    (classAction U σ (Additive.toMul (tensorValue U E' (isSplitTorus_tower U E E' hs) v)))⁻¹
  rw [eq_mul_inv_iff_mul_eq, mul_comm (Additive.toMul _), h3, mul_comm]
  rfl

end Langlands.Stabilization.TwistedElliptic.Adelic
