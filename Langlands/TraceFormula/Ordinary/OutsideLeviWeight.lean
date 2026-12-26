import Langlands.TraceFormula.Ordinary.OutsideInverse
import Langlands.TraceFormula.Ordinary.OutsideDepletion
import Langlands.LocalFactor.WeilDeligneEulerSum

/-! # Nontrivial central weights in the Levi's own Lie algebra -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Classical Filter Langlands.Global Langlands.LocalFactor
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.Stabilization.Global
open Langlands.Stabilization.Local.WeightedCharacters
open scoped CategoryTheory.MonObj Matrix.Norms.Operator

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

namespace Adjoint
variable {W : Type*} [Group W] {R : TwistedMatrixLGroup W}

private theorem normal_dual {g : ComplexGL R.n} {w : W}
    (h : (g, w) ∈ Subgroup.normalizer (R.group : Set _)) :
    g ∈ Subgroup.normalizer (R.dual : Set _) := by
  refine Subgroup.mem_normalizer_iff.mpr (fun x => ?_)
  change (x, (1 : W)) ∈ R.group ↔ (g * x * g⁻¹, (1 : W)) ∈ R.group
  simpa only [Prod.mk_mul_mk, Prod.inv_mk, mul_one, mul_inv_cancel, SetLike.mem_coe] using
    Subgroup.mem_normalizer_iff.mp h (x, 1)

/-- Keep the weight character and restrict the ambient group to the dual Levi. -/
def onLevi (A : AdjointTest R) : AdjointTest R where
  G := R.dual
  inc := le_rfl
  twist := by
    apply normal_dual (w := 1)
    refine Subgroup.mem_normalizer_iff.mpr fun x => ⟨R.twist_conj x, fun hx => ?_⟩
    simpa only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left] using
      R.twist_conj_inv _ hx
  normal := by
    rintro ⟨g,w⟩ h
    exact normal_dual (R.group.le_normalizer h)
  α := A.α
  onto := A.onto

theorem ad_fixed_on_levi (z : twistFixed R) {X : Mat R.n} (h : X ∈ matrixLie R.dual) :
    matrixAd z.val X = X := by
  obtain ⟨c, hc, _, hd⟩ := h
  have he : (fun t => z.val.val * (c t).val * (z.val⁻¹).val) = fun t => (c t).val := by
    funext t
    have hm : c t * z.val = z.val * c t := congrArg Prod.fst
      (Subgroup.mem_centralizer_iff.mp z.property.1.2 (c t, (1 : W)) (hc t))
    exact congrArg Units.val (show z.val * c t * z.val⁻¹ = c t by
      rw [← hm, mul_inv_cancel_right])
  have hd' := (hd.const_mul z.val.val).mul_const (z.val⁻¹).val
  rw [he, mul_assoc] at hd'
  exact hd'.unique hd

theorem onLevi_space (A : AdjointTest R) : (onLevi A).space = ⊥ := by
  apply eq_bot_iff.mpr
  intro X hX
  obtain ⟨z, hz⟩ := A.onto (-1)
  have h : matrixAd z.val X = (A.α z : ℂ) • X :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hX.2 z)
  rw [ad_fixed_on_levi z hX.1, hz] at h
  have hz' : X = -X := by simpa using h
  have ht : (2 : ℂ) • X = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hz'
  exact (Submodule.mem_bot ℂ).mpr ((smul_eq_zero.mp ht).resolve_left two_ne_zero)

end Adjoint

namespace PartialL

/-- The unit Euler product in any nonzero coordinate scale. -/
def unitProduct (k : ℝ) (hk : k ≠ 0) : PartialL where
  scale := k
  hs := hk
  value _ := 1
  mero _ _ := analyticAt_const.meromorphicAt
  nontrivial := ⟨0, Eventually.of_forall fun _ => one_ne_zero⟩

theorem order_unitProduct (k : ℝ) (hk : k ≠ 0) : (unitProduct k hk).FiniteOrder :=
  ⟨_, _, EntireOfFiniteOrder.const 1, EntireOfFiniteOrder.const 1, ⟨0, one_ne_zero⟩,
    fun _ _ => (one_mul _).symm⟩

end PartialL

namespace Satake
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)}

/-- A weight with trivial Euler factors, for indices outside a chosen set of representatives. -/
def Weight.onLevi (D : Weight U) : Weight U where
  test v hv := Adjoint.onLevi (D.test v hv)
  scale := D.scale
  nonzero := D.nonzero

theorem denominator_onLevi (D : Weight U) (p : U.Family V) (v : FinitePlace F) :
    denominator D.onLevi p v = 1 := by
  unfold denominator
  split
  · rfl
  next hv =>
    generalize p.value v hv = c
    refine Quotient.inductionOn c fun x => ?_
    have : Subsingleton (D.onLevi.test v (fun hb => hv (p.good hb))).space := by
      unfold Weight.onLevi
      rw [Adjoint.onLevi_space]
      infer_instance
    exact eulerPolynomial_of_subsingleton (Adjoint.action _ x.val x.property.1)

theorem hasL_onLevi (D : Weight U) (p : U.Family V) :
    HasL D.onLevi p (PartialL.unitProduct D.scale D.nonzero) := by
  refine ⟨rfl, 0, fun z _ => ⟨?_, one_ne_zero⟩⟩
  apply hasProd_one.congr_fun
  intro v
  by_cases hv : v ∈ V <;>
    simp [hv, EulerBlock.factor, EulerBlock.denominator, block, denominator_onLevi]

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
