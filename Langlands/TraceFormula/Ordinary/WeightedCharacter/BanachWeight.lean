import Langlands.TraceFormula.Ordinary.WeightedCharacter.RootCorrection

/-! # Smooth extension and the norm limit of a Banach-valued chamber sum -/

noncomputable section
open Filter Langlands.GMFamily Classical
open scoped ContDiff Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

namespace BanachWeight

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E)
    {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : Finset E → StrongDual ℝ a → F)

/-- Common domain of the chamber fractions. -/
def regular : Set (StrongDual ℝ a) := {Λ | ∀ S ∈ parabolics R a, theta a S Λ ≠ 0}

/-- Sum of the weighted operators or vectors at a displacement. -/
def weightedSum (Λ : StrongDual ℝ a) : F :=
  ∑ S ∈ parabolics R a, (theta a S Λ)⁻¹ • c S Λ

/-- Smoothness and agreement along adjacent walls on a neighborhood of zero. -/
def SmoothGerm : Prop :=
  ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), (∀ S ∈ parabolics R a, ContDiffAt ℝ ∞ (c S) Λ) ∧
    ∀ S ∈ parabolics R a, ∀ S' ∈ parabolics R a, ∀ v : a,
      IsAdjacentAlong R a S S' v → Λ v = 0 → c S Λ = c S' Λ

end BanachWeight

open BanachWeight

/-- Local Banach-space form of the smooth extension lemma for `(G,M)`-families. -/
def BanachWeightStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (c : Finset E → StrongDual ℝ a → F), SmoothGerm R a c →
    ∃ f : StrongDual ℝ a → F, ContDiff ℝ ∞ f ∧
      (f =ᶠ[𝓝[regular R a] 0] weightedSum R a c) ∧
      Tendsto (weightedSum R a c) (𝓝[regular R a] 0) (𝓝 (f 0)) ∧
      ∀ L : StrongDual ℂ F, HasWeight R a (fun S Λ => L (c S Λ)) (L (f 0))

end Langlands.TraceFormula.Ordinary.WeightedCharacter
