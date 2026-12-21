import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.TransferExtensionStatement

/-! # Proof of the extension of the proper Levi transfer from the rational base point

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1,
pp. 1204–1205. At the rational base point `u = dθ`, a correspondence of the forms by the
pointwise operator `γ_ω`, with equal norms, defines a linear isometry between the dense spaces of
forms; it extends to a unitary operator `H_P ≃ H_{u.P}`. Composing with the target translation by
`a * d⁻¹` gives the operator at `γ = aθ`, and the evaluations determine each operator uniquely.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.Endoscopy.RationalPullback

universe uG uH

section Translation

variable {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator `ρ(g)` of a norm-preserving representation, as a linear isometric
automorphism with inverse `ρ(g⁻¹)`. -/
def translationIsometry (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (g : G) :
    H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective { toLinearMap := ρ g, norm_map' := hρ g }
    fun y => ⟨ρ g⁻¹ y, ρ.self_inv_apply g y⟩

theorem translationIsometry_apply (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (g : G) (x : H) : translationIsometry ρ hρ g x = ρ g x :=
  rfl

end Translation

section Pointwise

variable {G : Type uG} [Group G]
  (θ : G ≃* G) (ω : G →* Circle) (Γ : Subgroup G) (hω : ∀ x ∈ Γ, ω x = 1)

/-- **The transfer at `γ = aθ` from the transfer at `u = dθ`**: right translation of the target
by `a * d⁻¹` turns `γ_ω` at `u` into `γ_ω` at `aθ`, since `u⁻¹ (g a d⁻¹) u = u⁻¹ g (aθ)`. -/
theorem rightAction_transfer_self (d a : G) (φ : Functions Γ) :
    rightAction _ (a * d⁻¹) (transfer θ ω Γ hω d d φ) = transfer θ ω Γ hω d a φ := by
  apply Subtype.ext
  funext g
  have he : point θ d d (g * (a * d⁻¹)) = point θ d a g := by
    simp only [point]
    congr 1
    group
  show (ω (point θ d d (g * (a * d⁻¹))) : ℂ) * φ.val (point θ d d (g * (a * d⁻¹))) =
    (ω (point θ d a g) : ℂ) * φ.val (point θ d a g)
  rw [he]

end Pointwise

section Forms

variable {G : Type uG} [Group G]
  {HP HQ : Type uH} [NormedAddCommGroup HP] [InnerProductSpace ℂ HP]
  [NormedAddCommGroup HQ] [InnerProductSpace ℂ HQ]
  {ρP : Representation ℂ G HP} {ρQ : Representation ℂ G HQ}
  (θ : G ≃* G) (ω : G →* Circle) (Γ : Subgroup G) (hω : ∀ x ∈ Γ, ω x = 1) (d : G)
  (RP : Realization ρP Γ) (RQ : Realization ρQ (Γ.map (adjoint θ d).toMonoidHom))

/-- The evaluation of the forms of `H_P` followed by `γ_ω` at the base point `u = dθ`. -/
def baseEval : RP.forms →ₗ[ℂ] Functions (Γ.map (adjoint θ d).toMonoidHom) :=
  (transfer θ ω Γ hω d d).comp RP.eval

theorem baseEval_apply (x : RP.forms) :
    baseEval θ ω Γ hω d RP x = transfer θ ω Γ hω d d (RP.eval x) :=
  rfl

/-- Under the norm comparison, the base evaluation is injective. -/
theorem baseEval_injective
    (hnorm : ∀ (x : RP.forms) (y : RQ.forms), RQ.eval y = transfer θ ω Γ hω d d (RP.eval x) →
      ‖(y : HQ)‖ = ‖(x : HP)‖) :
    Function.Injective (baseEval θ ω Γ hω d RP) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h0 := hnorm x 0 (by rw [map_zero, ← baseEval_apply, hx])
  rw [Submodule.coe_zero, norm_zero, eq_comm, norm_eq_zero] at h0
  exact Subtype.ext h0

/-- **The correspondence of forms**: the linear equivalence `RP.forms ≃ RQ.forms` sending `x` to
the unique form `y` with `RQ.eval y = γ_ω (RP.eval x)` at the base point. -/
def formsTransfer
    (hrange : Set.range (fun x : RP.forms => transfer θ ω Γ hω d d (RP.eval x)) =
      Set.range RQ.eval)
    (hnorm : ∀ (x : RP.forms) (y : RQ.forms), RQ.eval y = transfer θ ω Γ hω d d (RP.eval x) →
      ‖(y : HQ)‖ = ‖(x : HP)‖) :
    RP.forms ≃ₗ[ℂ] RQ.forms :=
  (LinearEquiv.ofInjective _ (baseEval_injective θ ω Γ hω d RP RQ hnorm)).trans
    ((LinearEquiv.ofEq _ _ (SetLike.coe_injective (by
      rw [LinearMap.coe_range, LinearMap.coe_range]
      exact hrange))).trans
      (LinearEquiv.ofInjective _ RQ.injective).symm)

theorem eval_formsTransfer
    (hrange : Set.range (fun x : RP.forms => transfer θ ω Γ hω d d (RP.eval x)) =
      Set.range RQ.eval)
    (hnorm : ∀ (x : RP.forms) (y : RQ.forms), RQ.eval y = transfer θ ω Γ hω d d (RP.eval x) →
      ‖(y : HQ)‖ = ‖(x : HP)‖) (x : RP.forms) :
    RQ.eval (formsTransfer θ ω Γ hω d RP RQ hrange hnorm x) =
      transfer θ ω Γ hω d d (RP.eval x) := by
  rw [← LinearEquiv.ofInjective_apply RQ.eval (h := RQ.injective)]
  simp only [formsTransfer, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply]
  rfl

end Forms

/-- **Extension of the proper Levi transfer from the rational base point.** -/
theorem transferExtension : TransferExtensionStatement.{uG, uH} := by
  intro G _ HP HQ _ _ _ _ _ _ ρP ρQ θ ω Γ hω d RP RQ hρQ hrange hnorm
  set f := formsTransfer θ ω Γ hω d RP RQ hrange hnorm
  have hf (x : RP.forms) : RQ.eval (f x) = transfer θ ω Γ hω d d (RP.eval x) :=
    eval_formsTransfer θ ω Γ hω d RP RQ hrange hnorm x
  have hfn (x : RP.forms) : ‖RQ.forms.subtype (f x)‖ = ‖RP.forms.subtype x‖ :=
    hnorm x (f x) (hf x)
  -- the unitary operator at the base point
  set T₀ : HP ≃ₗᵢ[ℂ] HQ := f.extendOfIsometry RP.forms.subtype RQ.forms.subtype
    RP.dense.denseRange_val RQ.dense.denseRange_val hfn
  have hT₀ (x : RP.forms) : T₀ x = (f x : HQ) :=
    LinearEquiv.extendOfIsometry_eq f RP.forms.subtype RQ.forms.subtype
      RP.dense.denseRange_val RQ.dense.denseRange_val hfn x
  let T : G → HP ≃ₗᵢ[ℂ] HQ := fun a => T₀.trans (translationIsometry ρQ hρQ (a * d⁻¹))
  have hT (a : G) (x : HP) : T a x = ρQ (a * d⁻¹) (T₀ x) := rfl
  have hTd (x : HP) : T d x = T₀ x := by
    rw [hT, mul_inv_cancel, map_one, Module.End.one_apply]
  have hreal (a : G) : RealizesTransfer θ ω Γ hω d a RP RQ (T a) := by
    have hmem (x : HP) (hx : x ∈ RP.forms) : T a x ∈ RQ.forms := by
      rw [hT, hT₀ ⟨x, hx⟩]
      exact RQ.invariant _ _ (f ⟨x, hx⟩).2
    refine ⟨hmem, fun x => ?_⟩
    have key : (⟨T a x, hmem x x.2⟩ : RQ.forms) =
        ⟨ρQ (a * d⁻¹) (f x), RQ.invariant _ _ (f x).2⟩ :=
      Subtype.ext (by
        show T a x = ρQ (a * d⁻¹) (f x)
        rw [hT, hT₀])
    rw [key, RQ.equivariant, hf, rightAction_transfer_self]
  refine ⟨T, hreal, fun a x => by rw [hT, hTd], fun a S hS => ?_⟩
  obtain ⟨hS₁, hS₂⟩ := hS
  obtain ⟨hT₁, hT₂⟩ := hreal a
  exact eq_of_eval_eq Γ RP RQ S (T a) hS₁ hT₁ fun x g => by rw [hS₂ x, hT₂ x]

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
