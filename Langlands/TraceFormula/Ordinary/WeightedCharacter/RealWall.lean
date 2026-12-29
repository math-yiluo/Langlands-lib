import Langlands.TraceFormula.Ordinary.WeightedCharacter.RealNormalization

/-! # Dependence on one wall coordinate after normalization -/

noncomputable section
namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v w t

/-- If the forward operators agree on fibers of a linear form on a dense
open domain, this holds globally for the real multiplier and the isometry. -/
def RealWallStatement : Prop :=
  ∀ {X : Type u} {E : Type t} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E → X)
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] [Nontrivial V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {Ω Ω' : Set X} {J : Ω → V →ₗ[ℂ] W} {J' : Ω' → W →ₗ[ℂ] V}
    {weight c : E → ℂ} {N : E → V ≃ₗᵢ[ℂ] W},
    RealNormalization z J J' weight c N →
    ∀ (l : E →L[ℝ] ℝ) (D : Set E), Dense D → IsOpen D →
    ∀ h : ∀ x ∈ D, z x ∈ Ω,
    (∀ x y (hx : x ∈ D) (hy : y ∈ D), l x = l y →
      J ⟨z x, h x hx⟩ = J ⟨z y, h y hy⟩) →
    ∀ x y, l x = l y → c x = c y ∧ N x = N y ∧ weight x = weight y

end Langlands.TraceFormula.Ordinary.WeightedCharacter
