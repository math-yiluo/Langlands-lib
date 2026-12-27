import Langlands.Stabilization.TwistedElliptic.PairTateCoordinates

/-! # Transfer of a Weil bar at a finite splitting field -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField groupCohomology
open scoped MonoidalCategory TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open GroupScheme Elliptic Elliptic.GlobalTateNakayama Elliptic.AdelicLocalization
open Endoscopy Endoscopy.LocalDuality ClassFieldTheory.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

section Tensor

universe u

variable {R G : Type u} [CommRing R] [Group G] [Fintype G] (A D : Rep.{u} R G)
  (a : cocycles₂ A)

/-- The transfer sum of a bar with coefficient `x` and Weil element
`(u,g)` in the extension determined by `a`. -/
def barTensor (u : A) (g : G) : D →+ A ⊗[R] D where
  toFun x := ∑ t : G, (A.ρ t u + a (t,g)) ⊗ₜ[R] D.ρ t x
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]

omit [Fintype G] in
private theorem factor_rule (s t g : G) (u : A) :
    A.ρ s (A.ρ t u + a (t,g)) + a (s,t*g) =
      (A.ρ (s*t) u + a (s*t,g)) + a (s,t) := by
  have ha : A.ρ s (a (t,g)) - a (s*t,g) + a (s,t*g) = a (s,t) :=
    sub_eq_zero.mp ((mem_cocycles₂_def (A := A) a).mp a.property s t g)
  rw [map_add, Rep.ρ_mul (A := A) s t, LinearMap.comp_apply, ← ha]
  abel

/-- The defect of invariance is the difference of two Tate cochains.
No norm condition on the cocharacter is needed. -/
theorem barTensor_action (u : A) (g : G) (x : D) (s : G) :
    (A ⊗ D).ρ s (barTensor A D a u g x) +
      Tate.normZeroCochain A D a (D.ρ g⁻¹ x) s =
    barTensor A D a u g x + Tate.normZeroCochain A D a x s := by
  have hr (b : G → A ⊗[R] D) : (∑ t : G, b (t * g)) = ∑ t : G, b t :=
    Equiv.sum_comp (Equiv.mulRight g) b
  have hl (b : G → A ⊗[R] D) : (∑ t : G, b (s * t)) = ∑ t : G, b t :=
    Equiv.sum_comp (Equiv.mulLeft s) b
  simp only [barTensor, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Tate.normZeroCochain, map_sum]
  rw [← hr (fun t => a (s,t) ⊗ₜ[R] D.ρ (s*t) (D.ρ g⁻¹ x)),
    ← hl (fun t => (A.ρ t u + a (t,g)) ⊗ₜ[R] D.ρ t x),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have he (v : A) : (A ⊗ D).ρ s (v ⊗ₜ[R] D.ρ t x) =
      A.ρ s v ⊗ₜ[R] D.ρ (s*t) x := by
    rw [Rep.ρ_mul (A := D) s t, LinearMap.comp_apply]
    exact TensorProduct.map_tmul (A.ρ s) (D.ρ s) _ _
  have hx : D.ρ (s * (t * g)) (D.ρ g⁻¹ x) = D.ρ (s*t) x := by
    rw [← LinearMap.comp_apply, ← Rep.ρ_mul, ← mul_assoc, mul_inv_cancel_right]
  rw [he, hx, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul, factor_rule]

/-- Composing two bars uses the right action of the first group element
on the coefficient of the second bar. -/
theorem barTensor_mul (u v : A) (g h : G) (x : D) :
    barTensor A D a (u + A.ρ g v + a (g,h)) (g*h) x =
      barTensor A D a u g x + barTensor A D a v h (D.ρ g⁻¹ x) := by
  have hr (b : G → A ⊗[R] D) : (∑ t : G, b (t * g)) = ∑ t : G, b t :=
    Equiv.sum_comp (Equiv.mulRight g) b
  simp only [barTensor, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [← hr (fun t => (A.ρ t v + a (t,h)) ⊗ₜ[R] D.ρ t (D.ρ g⁻¹ x)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hx : D.ρ (t*g) (D.ρ g⁻¹ x) = D.ρ t x := by
    rw [← LinearMap.comp_apply, ← Rep.ρ_mul, mul_inv_cancel_right]
  rw [hx, ← TensorProduct.add_tmul, add_assoc u, map_add, add_assoc, factor_rule]
  rw [add_comm (_ + _) (a (t,g)), add_assoc]

end Tensor

namespace AtLevel

attribute [local instance] level_numberField levelFintype relativeIdeleClassAction

variable {F : Type} [Field F] [NumberField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (E : Level F)
  (ht : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
  (c : RelativeIdeleCocycle F E)

/-- Transfer into the geometric adelic class group of a torus. -/
def barValue (w : c.Extension) : Multiplicative (latRep F T E) →* TorusAdeleQuotient F T :=
  AddMonoidHom.toMultiplicativeLeft ((evalTensor F T E ht).comp
    (barTensor (classRep F E) (latRep F T E) c.toCocycle₂ (Additive.ofMul w.left) w.right))

theorem barValue_action (w : c.Extension) (x : latRep F T E) (σ : Gal F) :
    σ • barValue E ht c w (Multiplicative.ofAdd x) *
        one E ht c.toCocycle₂ ((latRep F T E).ρ w.right⁻¹ x) σ =
      barValue E ht c w (Multiplicative.ofAdd x) * one E ht c.toCocycle₂ x σ := by
  let b := barTensor (classRep F E) (latRep F T E) c.toCocycle₂ (Additive.ofMul w.left) w.right x
  change σ • (evalTensor F T E ht b).toMul * _ = (evalTensor F T E ht b).toMul * _
  apply Additive.ofMul.injective
  rw [ofMul_mul, ofMul_mul, ← evalTensor_equivariant]
  simp only [one, ofMul_toMul, ← map_add]
  exact congrArg (evalTensor F T E ht) (barTensor_action (classRep F E) (latRep F T E)
    c.toCocycle₂ (Additive.ofMul w.left) w.right x (resE F E σ))

theorem barValue_mul (w v : c.Extension) (x : latRep F T E) :
    barValue E ht c (w*v) (Multiplicative.ofAdd x) =
      barValue E ht c w (Multiplicative.ofAdd x) *
        barValue E ht c v (Multiplicative.ofAdd ((latRep F T E).ρ w.right⁻¹ x)) := by
  have h := congrArg (evalTensor F T E ht) (barTensor_mul (classRep F E) (latRep F T E)
    c.toCocycle₂ (Additive.ofMul w.left) (Additive.ofMul v.left) w.right v.right x)
  rw [map_add] at h
  exact congrArg Additive.toMul h

end AtLevel
end Langlands.Stabilization.TwistedElliptic.TorusClass
