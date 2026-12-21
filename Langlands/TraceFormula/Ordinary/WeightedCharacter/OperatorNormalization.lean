import Langlands.TraceFormula.Ordinary.WeightedCharacter.BanachWeight
import Langlands.TraceFormula.Ordinary.WeightedCharacter.TraceChambers

/-! # Operator limits for normalized weighted characters on smooth blocks -/

noncomputable section
open Filter Langlands.GMFamily Langlands.Analysis.OperatorIdeals
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v w

open TraceChambers BanachWeight

namespace OperatorNormalization

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (A : Finset E) (r s : E → ℂ → ℂ)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S) (x : StrongDual ℝ a)
    (P Q : H →L[ℂ] H)

/-- The normalized shift between the two outer test factors. -/
def block (S : Finset E) (Λ : StrongDual ℝ a) : H →L[ℂ] H :=
  Q.comp ((shift a N x S Λ).comp P)

/-- The same block with the half shift of the regularized quotient. -/
def canonicalBlock (S : Finset E) (Λ : StrongDual ℝ a) : H →L[ℂ] H :=
  canonicalFamily a A r s (fun _ _ _ => 1) x S Λ • block a N x P Q S Λ

/-- At a regular base point, undo the original normalization and insert the µ half shift. -/
def regularBlock (S : Finset E) (Λ : StrongDual ℝ a) : H →L[ℂ] H :=
  regularMuFamily a A r s (fun _ _ _ => 1) x S Λ • block a N x P Q S Λ

/-- Operator norm limit of a chamber sum, used where convergence is proved. -/
def limitOp (D : Finset E → StrongDual ℝ a → H →L[ℂ] H) : H →L[ℂ] H :=
  limUnder (𝓝[regular R a] 0) (weightedSum R a D)

end OperatorNormalization

open OperatorNormalization

/-- The normalized and canonical weighted operators on a smooth block, with their traces. -/
def OperatorNormalizationStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ A : Finset E, A ⊆ R → (∀ α ∈ A, restrictedRoot a α ≠ 0) →
    ∀ r s : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r α) (s α)) →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S), RankOneTransitions R a N →
    ∀ (x : StrongDual ℝ a) (P Q : H →L[ℂ] H),
    (∀ S ∈ parabolics R a, AnalyticAt ℝ (block a N x P Q S) 0) →
    let D := block a N x P Q
    let Dμ := canonicalBlock a A r s N x P Q
    let W := limitOp R a D
    let Wμ := limitOp R a Dμ
    Tendsto (weightedSum R a D) (𝓝[regular R a] 0) (𝓝 W) ∧
    Tendsto (weightedSum R a Dμ) (𝓝[regular R a] 0) (𝓝 Wμ) ∧
    (x ∈ regularAxis a A r s →
      Tendsto (weightedSum R a (regularBlock a A r s N x P Q)) (𝓝[regular R a] 0) (𝓝 Wμ)) ∧
    (a = centralSpace R → W = Q.comp P ∧ Wμ = Q.comp P) ∧
    ∀ B : H →L[ℂ] H, IsTraceClass B →
      let I := (P.comp B).comp Q
      let T := traced a N (fun _ => I)
      IsTraceClass I ∧ IsTraceClass (W.comp B) ∧ IsTraceClass (Wμ.comp B) ∧
      operatorTrace (W.comp B) = weight R a (T x) ∧
      operatorTrace (Wμ.comp B) = canonicalWeight R a A r s T x

end Langlands.TraceFormula.Ordinary.WeightedCharacter
