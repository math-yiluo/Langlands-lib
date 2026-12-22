import Langlands.TraceFormula.Ordinary.WeightedCharacter.FixedLevel

/-! # Smooth dependence of the weighted trace on the unitary axis -/

open Langlands.Analysis.OperatorIdeals Langlands.GMFamily
open scoped InnerProductSpace ContDiff

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open TraceChambers FixedLevel

universe u v w

/-- Analytic intertwiners on a fixed finite level preserve the differentiability order
of the matrix entries of the test through the weighted limit and µ continuation. -/
def SmoothAxisStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ A : Finset E, A ⊆ R → (∀ α ∈ A, restrictedRoot a α ≠ 0) →
    ∀ r s : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r α) (s α)) →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S), RankOneTransitions R a N →
    ∀ (V : Submodule ℂ H) [FiniteDimensional ℂ V],
      (∀ S ∈ parabolics R a, ∀ z ∈ V, AnalyticOnNhd ℝ (fun x => N S x z) Set.univ) →
      ∀ (I : StrongDual ℝ a → H →L[ℂ] H) (n : WithTop ℕ∞),
        (∀ x, (project V).comp (I x) = I x ∧ (I x).comp (project V) = I x) →
        (∀ y z : V, ContDiff ℝ n (fun x => ⟪(y : H), I x (z : H)⟫_ℂ)) →
        let T := traced a N I
        let U := fun x => weight R a (T x)
        let W := canonicalWeight R a A r s T
        (∀ x, AnalyticChambers R a (traced a N (fun _ => I x))) ∧
        (∀ x, HasWeight R a (T x) (U x) ∧
          HasWeight R a (canonicalFamily a A r s T x) (W x)) ∧
        ContDiff ℝ n U ∧ ContDiff ℝ n W ∧
        (∀ x ∈ regularAxis a A r s, HasWeight R a (regularMuFamily a A r s T x) (W x)) ∧
        (∀ z : StrongDual ℝ a → ℂ, Continuous z →
          (∀ x ∈ regularAxis a A r s, HasWeight R a (regularMuFamily a A r s T x) (z x)) →
          z = W)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
