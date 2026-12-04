import Langlands.TraceFormula.HilbertSumTwistPermutation
import Langlands.TraceFormula.QuotientRightRegular
import Langlands.TraceFormula.TwistedOrbital

/-! # The unitary twist on a left quotient -/

noncomputable section

namespace Langlands.TraceFormula

open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open MeasureTheory

universe u v

section Quotient

variable {G : Type u} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
  [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  (ν : Measure (LeftQuotient Γ))
  (θ : G ≃ₜ* G) (hθ : ∀ x : G, θ x ∈ Γ ↔ x ∈ Γ)
  (hν : MeasurePreserving (quotientAutomorphism Γ θ hθ).symm ν ν)

omit [TopologicalSpace G] [BorelSpace (LeftQuotient Γ)] in
private theorem compMeasurePreserving_congr {f g : LeftQuotient Γ → LeftQuotient Γ}
    (hf : MeasurePreserving f ν ν) (hg : MeasurePreserving g ν ν)
    (h : f = g) (φ : Lp ℂ 2 ν) :
    Lp.compMeasurePreserving f hf φ = Lp.compMeasurePreserving g hg φ := by
  subst g
  rfl

include θ hθ hν in
/-- Inverse pullback on the left quotient is a linear isometric equivalence,
with direct pullback as its inverse. -/
def quotientTwistIsometry : Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν := by
  let t := (quotientAutomorphism Γ θ hθ).toMeasurableEquiv
  have hs : MeasurePreserving t.symm ν ν := hν
  have ht : MeasurePreserving t ν ν := MeasurePreserving.symm t.symm hs
  refine LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ t.symm hs) ?_
  intro φ
  refine ⟨Lp.compMeasurePreserving t ht φ, ?_⟩
  change Lp.compMeasurePreserving t.symm hs (Lp.compMeasurePreserving t ht φ) = φ
  rw [← Lp.compMeasurePreserving_comp_apply,
    compMeasurePreserving_congr Γ ν _ (MeasurePreserving.id ν) t.self_comp_symm]
  exact Lp.compMeasurePreserving_id_apply φ

@[simp] theorem quotientTwistIsometry_apply (φ : Lp ℂ 2 ν) :
    quotientTwistIsometry Γ ν θ hθ hν φ = twistOperator Γ θ hθ ν hν φ :=
  rfl

variable [IsTopologicalGroup G]

/-- Inverse pullback intertwines right translation by `g` with translation
by `θ g` on the same quotient. -/
theorem quotientTwistIsometry_rightRegular
    (hR : ∀ g : G, MeasurePreserving (rightTranslate Γ g) ν ν)
    (g : G) (φ : Lp ℂ 2 ν) :
    quotientTwistIsometry Γ ν θ hθ hν (quotientRightRegular Γ ν hR g φ) =
      quotientRightRegular Γ ν hR (θ g) (quotientTwistIsometry Γ ν θ hθ hν φ) := by
  let t := (quotientAutomorphism Γ θ hθ).symm
  change Lp.compMeasurePreserving t hν
    (Lp.compMeasurePreserving (rightTranslate Γ g) (hR g) φ) =
      Lp.compMeasurePreserving (rightTranslate Γ (θ g)) (hR (θ g))
        (Lp.compMeasurePreserving t hν φ)
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  apply compMeasurePreserving_congr Γ ν
  funext q
  induction q using Quotient.inductionOn with
  | _ x =>
    change rightTranslate Γ g (t (Quotient.mk _ x)) =
      t (rightTranslate Γ (θ g) (Quotient.mk _ x))
    simp only [t, rightTranslate_mk, quotientAutomorphism_symm_mk, map_mul,
      ContinuousMulEquiv.symm_apply_apply]

end Quotient

section Spectral

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {J : Type v} (W : J → Submodule ℂ H) [∀ j, CompleteSpace (W j)]

/-- In the Hilbert-sum trace of a twisted product, only the summands fixed by the
permutation can contribute. -/
theorem twistedProduct_trace_hasSum_fixed
    (hW : IsHilbertSum ℂ (fun j => W j) (fun j => (W j).subtypeₗᵢ))
    (B U : H →L[ℂ] H) (τ : J → J)
    (hB : ∀ j x, x ∈ W j → B x ∈ W j) (hU : ∀ j x, x ∈ W j → U x ∈ W (τ j))
    (htrace : IsTraceClass (B * U)) :
    letI : DecidablePred (fun j => τ j = j) := Classical.decPred _
    HasSum (fun j => if τ j = j then operatorTrace (summandCompression (W j) (B * U)) else 0)
      (operatorTrace (B * U)) := by
  classical
  have heq : (fun j => if τ j = j then operatorTrace (summandCompression (W j) (B * U)) else 0) =
      fun j => operatorTrace (summandCompression (W j) (B * U)) := by
    funext j
    by_cases hj : τ j = j
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, summandCompression_mul_twist_eq_zero W hW B U τ hB hU j hj,
        operatorTrace_zero]
  rw [heq]
  exact (hilbertSum_trace_hasSum W hW (B * U) htrace).2

end Spectral

end Langlands.TraceFormula
