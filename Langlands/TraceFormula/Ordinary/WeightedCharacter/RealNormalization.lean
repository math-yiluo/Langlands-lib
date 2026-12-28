import Langlands.TraceFormula.Ordinary.WeightedCharacter.StandardUnitary

/-! # Real multipliers on a real parameter space -/

noncomputable section
open Langlands Langlands.Plancherel
open scoped NNReal

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u i y v w t

/-- A common real multiplier for a pair of operators and their analytic
unitary normalization in both directions. -/
def RealNormalization {X : Type u} {Ω Ω' : Set X}
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {E : Type t} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : E → X) (J : Ω → V →ₗ[ℂ] W) (J' : Ω' → W →ₗ[ℂ] V)
    (weight c : E → ℂ) (N : E → V ≃ₗᵢ[ℂ] W) : Prop :=
  AnalyticOnNhd ℝ c Set.univ ∧
  (∀ v, AnalyticOnNhd ℝ (fun x => N x v) Set.univ) ∧
  (∀ w, AnalyticOnNhd ℝ (fun x => (N x).symm w) Set.univ) ∧
  ∀ x, c x = ((c x).re : ℂ) ∧ c x ^ 2 = weight x ∧
    (∀ h : z x ∈ Ω, (N x).toLinearIsometry.toLinearMap = c x • J ⟨z x, h⟩) ∧
    (∀ h : z x ∈ Ω', (N x).symm.toLinearIsometry.toLinearMap = c x • J' ⟨z x, h⟩)

/-- Lift the residual phase on an analytic family of twists. Its half phase
makes the two multipliers equal even when the clearing product has zeros. -/
def RealNormalizationStatement : Prop :=
  ∀ {H : Type u} [Group H] [TopologicalSpace H] {κ : Type i}
    {ν : κ → (H →* ℝ≥0ˣ)} {Y : Type y} [TopologicalSpace Y]
    (χ : Y → unramifiedCharacters ν)
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {Ω Ω' : Set (unramifiedCharacters ν)} (J : Ω → V →ₗ[ℂ] W) (J' : Ω' → W →ₗ[ℂ] V)
    (q m d : unramifiedRegularFunctions ν), TorusNormalization.{t} χ J J' q m d →
    ∀ {E : Type t} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → Y),
    (∀ g, AnalyticOnNhd ℝ (fun x => unramifiedEvaluation ν g (χ (f x))) Set.univ) →
    let z := χ ∘ f
    let weight := fun x => q.val (z x) ^ 2 * (m.val (z x) / d.val (z x))
    ∃ c N, RealNormalization z J J' weight c N ∧ ∀ x, c x = 0 ↔ q.val (z x) = 0

end Langlands.TraceFormula.Ordinary.WeightedCharacter
