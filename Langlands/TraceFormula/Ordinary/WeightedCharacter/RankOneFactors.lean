import Langlands.TraceFormula.Ordinary.WeightedCharacter.SquareUnitary

/-! # Opposite factors of an ambient-invariant normalization in relative rank one -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NNReal Topology
open Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v w t

attribute [local instance] fixedPoleTopology

/-- On a line meeting every unitary orbit of the ambient group, the scalar
quotient of opposite factors recovers the phase even at singular parameters.
Their reciprocals normalize the two compact continuations on every translate. -/
def RankOneFactorsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (f : H ⟶ G)
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {Ω Ω' : Set (unramifiedCharacters (fun a => (rationalNormCharacters H a).toMul))}
    (J : Ω → V →ₗ[ℂ] W) (J' : Ω' → W →ₗ[ℂ] V)
    (q m d : unramifiedRegularFunctions (fun a => (rationalNormCharacters H a).toMul)),
    FixedNormalization.{u,v,w,t} f J J' q m d →
    ∀ (τ : ℂ → unramifiedCharacters (fun a => (rationalNormCharacters H a).toMul))
      (ρ : ℝ → unitaryUnramifiedCharacters (fun a => (rationalNormCharacters H a).toMul)),
    (∀ g, AnalyticOnNhd ℂ (fun z => unramifiedEvaluation _ g (τ z)) Set.univ) →
    (∀ a, τ (axis a) = unitaryToUnramified H (ρ a)) →
    (∀ y, ∃ x a, y = rationalUnitaryUnramifiedCharacterRestrict f x * ρ a) →
    let Z := unitaryToUnramified H
    let σ := fun y => m.val (Z y) / d.val (Z y)
    ∃ r s : ℂ → ℂ, IsOppositePair r s ∧
      (∀ a, ∀ᶠ z in 𝓝 (axis a),
        q.val (τ z) ^ 2 * (m.val (τ z) / d.val (τ z)) = (r z * s z)⁻¹) ∧
      ∀ x a, let y := rationalUnitaryUnramifiedCharacterRestrict f x * ρ a
        axisRatio r s (axis a) = polarPhase (σ y) ∧
        (q.val (Z y) ≠ 0 ↔ AnalyticAt ℂ r (axis a) ∧ AnalyticAt ℂ s (axis a) ∧
          r (axis a) ≠ 0 ∧ s (axis a) ≠ 0) ∧
        q.val (Z y) ^ 2 * σ y = (r (axis a) * s (axis a))⁻¹ ∧
        ∀ A B U, ClearedFamily Z q J A → ClearedFamily Z q J' B →
          BalancedUnitary.{_,v,w,t} σ A B U →
          (∀ h : Z y ∈ Ω, (U y).toLinearIsometry.toLinearMap =
            (r (axis a))⁻¹ • J ⟨Z y, h⟩) ∧
          (∀ h : Z y ∈ Ω', (U y).symm.toLinearIsometry.toLinearMap =
            (s (axis a))⁻¹ • J' ⟨Z y, h⟩)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
