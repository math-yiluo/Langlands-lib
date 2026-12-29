import Langlands.TraceFormula.Ordinary.WeightedCharacter.RealNormalization

/-! # Coherence of real normalization under scaled composition -/

noncomputable section
namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v w s t

/-- Real normalizations turn a real rescaling in a composition of
operators into a parameter-independent sign. -/
def RealCompositionStatement : Prop :=
  ∀ {X : Type u} {E : Type t} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E → X)
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] [Nontrivial V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {S : Type s} [NormedAddCommGroup S] [NormedSpace ℂ S]
    {A A' B B' C C' : Set X}
    {P : A → V →ₗ[ℂ] W} {P' : A' → W →ₗ[ℂ] V}
    {Q : B → W →ₗ[ℂ] S} {Q' : B' → S →ₗ[ℂ] W}
    {R : C → V →ₗ[ℂ] S} {R' : C' → S →ₗ[ℂ] V}
    {a b c p q r : E → ℂ}
    {U : E → V ≃ₗᵢ[ℂ] W} {T : E → W ≃ₗᵢ[ℂ] S} {N : E → V ≃ₗᵢ[ℂ] S},
    RealNormalization z P P' a p U → RealNormalization z Q Q' b q T →
    RealNormalization z R R' c r N → Dense {x | z x ∈ A ∧ z x ∈ B ∧ z x ∈ C} →
    ∀ k : ℝ,
    (∀ x (ha : z x ∈ A) (hb : z x ∈ B) (hc : z x ∈ C),
      (Q ⟨z x, hb⟩).comp (P ⟨z x, ha⟩) = (k : ℂ) • R ⟨z x, hc⟩) →
    (∀ x, c x = (k : ℂ) ^ 2 * a x * b x) ∧
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ x,
      (k : ℂ) * p x * q x = ε * r x ∧ ∀ v, T x (U x v) = ε • N x v

end Langlands.TraceFormula.Ordinary.WeightedCharacter
