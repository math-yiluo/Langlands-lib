import Langlands.TraceFormula.TwistedDiscrete.Basic

/-! # Norms of bounded intertwiners from a pointed irreducible representation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.L2Factorization
  Langlands.TraceFormula.IsotypicTrace

universe uG uH

variable {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)

/-- A bounded intertwiner `T` out of `P.space` multiplies norms by `‖T w₀‖`. -/
theorem norm_intertwiner_apply (P : PointedIrreducible ρ) {T : P.space →L[ℂ] H}
    (hT : T ∈ intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)) (v : P.space) :
    ‖T v‖ = ‖T P.point‖ * ‖v‖ := by
  have h := congrArg norm (inner_intertwiners (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ)
    (boundedAction_inner hρ) (P.minimal hρ) P.point P.norm_point hT hT v v)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    norm_mul, norm_pow, norm_pow, norm_pow, RCLike.norm_ofReal, RCLike.norm_ofReal,
    RCLike.norm_ofReal, abs_norm, abs_norm, abs_norm, ← mul_pow] at h
  exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    two_ne_zero).mp h

end Langlands.TraceFormula.TwistedDiscrete
