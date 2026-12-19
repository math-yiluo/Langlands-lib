import Langlands.TraceFormula.TwistedDiscrete.FixedIsotypicTraceProof
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace

/-! # The identity twist on the discrete part

For `θ = id`, `ω = 1` and `U = id`, the twisted covariance and the self-intertwining relation
hold trivially, and the operator induced on the multiplicity space of an irreducible
subrepresentation by the identity is the identity. The operator trace of the identity of a
complex Hilbert space is its dimension, `0` in infinite dimension. Combined with the trace of a
fixed isotypic part (`FixedIsotypicTraceStatement`), this gives the untwisted multiplicity
formula (`identityTwistStatement_of_fixedIsotypicTrace`), and with the proof
`fixedIsotypicTrace` it proves `IdentityTwistStatement` (`identityTwist`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.L2Factorization
  Langlands.TraceFormula.IsotypicTrace

universe uG uH uM

section Trace

/-- The operator trace of the identity of a complex Hilbert space is `Module.finrank`: its
dimension when it is finite-dimensional, and `0` otherwise, where the diagonal sum of the
identity in a Hilbert basis does not converge. -/
theorem operatorTrace_id_eq_finrank (M : Type uM) [NormedAddCommGroup M]
    [InnerProductSpace ℂ M] [CompleteSpace M] :
    operatorTrace (ContinuousLinearMap.id ℂ M) = Module.finrank ℂ M := by
  by_cases hM : FiniteDimensional ℂ M
  · rw [operatorTrace_eq_linearMap_trace, ContinuousLinearMap.coe_id, LinearMap.trace_id]
  · rw [Module.finrank_of_not_finite hM, Nat.cast_zero]
    unfold operatorTrace traceIn
    set w := Classical.choose (exists_hilbertBasis ℂ M)
    set b : HilbertBasis w ℂ M := Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ M))
    have hinf : Infinite w := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      have : Fintype w := Fintype.ofFinite w
      exact hM (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
    have h1 : ∀ i, inner ℂ (b i) (ContinuousLinearMap.id ℂ M (b i)) = (1 : ℂ) := fun i => by
      rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
      simp
    simp_rw [h1]
    exact tsum_eq_zero_of_not_summable (by rw [summable_const_iff]; exact one_ne_zero)

end Trace

section Identity

variable {G : Type uG} [Group G] {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The identity is a twist for `θ = id` and `ω = 1`. -/
theorem twistCovariant_refl (ρ : Representation ℂ G H) :
    TwistCovariant ρ (MulEquiv.refl G) 1 (LinearIsometryEquiv.refl ℂ H) := by
  intro g x
  simp

/-- The identity of any subspace is a twisted self-intertwiner for `θ = id` and `ω = 1`. -/
theorem isTwistedSelfIntertwiner_refl (ρ : Representation ℂ G H) (W : Submodule ℂ H) :
    IsTwistedSelfIntertwiner ρ (MulEquiv.refl G) 1 W (LinearIsometryEquiv.refl ℂ W) := by
  intro g x y hy
  simp [hy]

variable [CompleteSpace H]

/-- The identity twist induces the identity on the multiplicity space. -/
theorem twistedMultiplicityOperator_refl {ρ : Representation ℂ G H}
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (hU : TwistCovariant ρ (MulEquiv.refl G) 1 (LinearIsometryEquiv.refl ℂ H))
    (P : PointedIrreducible ρ)
    (hA : IsTwistedSelfIntertwiner ρ (MulEquiv.refl G) 1 P.space
      (LinearIsometryEquiv.refl ℂ P.space)) :
    twistedMultiplicityOperator hρ hU P (LinearIsometryEquiv.refl ℂ P.space) hA =
      ContinuousLinearMap.id ℂ (multiplicity hρ P) := by
  refine ContinuousLinearMap.ext fun m => Subtype.ext ?_
  rw [twistedMultiplicityOperator_apply]
  exact lift_apply_w₀ (boundedAction ρ hρ) ⊤ P.space (P.invariant hρ) (boundedAction_inner hρ)
    (P.minimal hρ) P.point P.norm_point m

end Identity

/-- `IdentityTwistStatement` follows from `FixedIsotypicTraceStatement`: for the identity twist
the operator on the multiplicity space is the identity, whose operator trace is
`Module.finrank`. -/
theorem identityTwistStatement_of_fixedIsotypicTrace
    (hfix : FixedIsotypicTraceStatement.{uG, uH}) : IdentityTwistStatement.{uG, uH} := by
  intro G _ H _ _ _ ρ hρ
  refine ⟨twistCovariant_refl ρ, fun P => ⟨isTwistedSelfIntertwiner_refl ρ P.space,
    fun hU hA => ⟨twistedMultiplicityOperator_refl hρ hU P hA, fun _ => ?_⟩,
    fun X hX hXtr => ?_⟩⟩
  · rw [twistedMultiplicityOperator_refl, operatorTrace_id_eq_finrank]
  · have hcomp : X ∘L (LinearIsometryEquiv.refl ℂ H).toContinuousLinearEquiv.toContinuousLinearMap
        = X := by
      ext x
      rfl
    have hcompP : summandCompression P.space X ∘L
        (LinearIsometryEquiv.refl ℂ P.space).toContinuousLinearEquiv.toContinuousLinearMap =
          summandCompression P.space X := by
      ext x
      rfl
    obtain ⟨-, -, htr⟩ := hfix ρ hρ (MulEquiv.refl G) 1 (LinearIsometryEquiv.refl ℂ H)
      (twistCovariant_refl ρ) X hX P (LinearIsometryEquiv.refl ℂ P.space)
      (isTwistedSelfIntertwiner_refl ρ P.space) (by rwa [hcomp])
    rwa [hcomp, hcompP, twistedMultiplicityOperator_refl, operatorTrace_id_eq_finrank] at htr

/-- The untwisted multiplicity formula: `IdentityTwistStatement` holds. -/
theorem identityTwist : IdentityTwistStatement.{uG, uH} :=
  identityTwistStatement_of_fixedIsotypicTrace fixedIsotypicTrace

end Langlands.TraceFormula.TwistedDiscrete
