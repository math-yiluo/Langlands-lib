import Langlands.TraceFormula.Ordinary.WeightedCharacter.LeviProduct
import Langlands.TraceFormula.Ordinary.WeightedCharacter.TraceChambers

/-! # Normalized traces in the Levi expansion -/

noncomputable section
open Filter Langlands.GMFamily Langlands.Analysis.OperatorIdeals
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open TraceChambers
universe u v w v' w'

/-- Compatibility of normalized intertwiners under induction in stages at `x`.
The source identification can vary with the displacement in the smaller dual space.
Its inverse relative to the identification at zero must preserve the finite level. -/
def IsLeviStage {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a L : Submodule ℝ E)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S) (x : StrongDual ℝ a)
    (V : Submodule ℂ H) (I : H →L[ℂ] H)
    {F : Type v'} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {D : Finset E → Type w'} [∀ Q, NormedAddCommGroup (D Q)] [∀ Q, InnerProductSpace ℂ (D Q)]
    (M : ∀ Q, StrongDual ℝ L → F ≃ₗᵢ[ℂ] D Q) (B : F →L[ℂ] F) : Prop :=
  ∃ e : StrongDual ℝ L → H ≃ₗᵢ[ℂ] F,
    (∀ z, B (e 0 z) = e 0 (I z)) ∧
    (∀ z ∈ V, Tendsto (fun Λ => (e Λ).symm (e 0 z)) (𝓝 0) (𝓝 z)) ∧
    (∀ Λ, ∀ z ∈ V, (e Λ).symm (e 0 z) ∈ V) ∧
    ∀ Q ∈ parabolics R L, ∀ S ∈ parabolics R a, Q ⊆ S →
      ∃ t : K S ≃ₗᵢ[ℂ] D Q, ∀ Λ,
        (N S (x + extendParam L a Λ)).trans t = (e Λ).trans (M Q Λ)

/-- A finite-level criterion for the Levi terms in the change of normalization
and for descent of the normalized trace. -/
def LeviTraceStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ A : Finset E, A ⊆ R → ∀ r s : E → ℂ → ℂ, (∀ α ∈ A, IsOppositePair (r α) (s α)) →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S), RankOneTransitions R a N →
    ∀ (x : StrongDual ℝ a) (V : Submodule ℂ H) [FiniteDimensional ℂ V] (I : H →L[ℂ] H),
    (∀ z, I z ∈ V) →
    (∀ S ∈ parabolics R a, ∀ z ∈ V, AnalyticAt ℝ (fun Λ => N S (x + Λ) z) 0) →
    ∀ {F : Submodule ℝ E → Type v'} [∀ L, NormedAddCommGroup (F L)]
    [∀ L, InnerProductSpace ℂ (F L)] [∀ L, CompleteSpace (F L)]
    {D : Submodule ℝ E → Finset E → Type w'} [∀ L Q, NormedAddCommGroup (D L Q)]
    [∀ L Q, InnerProductSpace ℂ (D L Q)]
    (M : ∀ (L : Submodule ℝ E) Q, StrongDual ℝ L → F L ≃ₗᵢ[ℂ] D L Q)
    (B : ∀ L, F L →L[ℂ] F L),
    (∀ L ∈ leviSpaces R a, IsLeviStage R a L N x V I (M L) (B L)) →
    let T := traced a N (fun _ => I)
    let U := fun L => traced L (M L) (fun _ => B L) 0
    let J := fun L => weight R L (U L)
    (∀ L ∈ leviSpaces R a, IsTraceClass (B L) ∧
      HasWeight R L (U L) (weight R L (inducedFamily R L a (T x))) ∧
      ∀ ξ ∈ a ⊓ Lᗮ, CentreReduction.IsGenericOffset R L (centralSpace R) a ξ →
        J L = ∑ b ∈ leviSpaces R a, (dDescent L (centralSpace R) a b : ℂ) *
          faceWeight R a (T x) (descentSection R L (centralSpace R) ξ b)) ∧
    canonicalWeight R a A r s T x =
      ∑ L ∈ leviSpaces R a, leviCoefficient R a L A (quotientShift a r s x) * J L

end Langlands.TraceFormula.Ordinary.WeightedCharacter
