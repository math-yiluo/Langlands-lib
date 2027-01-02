import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupSchwartzSlice

/-! # Uniqueness from elementary tensors on the central Schwartz space -/

open scoped Pointwise

namespace Langlands.TraceFormula.Ordinary.CentralSchwartz

open HarishChandraSchwartz (CompactOpenSubgroup)

universe u v w

/-- A continuous height descending to the quotient, bi-invariant at a compact
open level, with sublevels bounded modulo the subgroup. -/
def IsCentralHeight {G : Type u} [Group G] [TopologicalSpace G]
    (Z : Subgroup G) (σ : G → ℝ) : Prop :=
  Continuous σ ∧ (∀ (z : Z) x, σ (z.val * x) = σ x) ∧
    (∃ K : CompactOpenSubgroup G, ∀ a ∈ K.toSubgroup, ∀ b ∈ K.toSubgroup, ∀ x,
      σ (a * x * b) = σ x) ∧
    ∀ n : ℝ, ∃ B : Set G, IsCompact B ∧ {x | σ x ≤ n} ⊆ (Z : Set G) * B

/-- Elementary tensors determine continuous linear maps. Each pair of
continuous linear functionals admits a unique product distribution. -/
def ProductStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Nonempty (CompactOpenSubgroup G)] (H : Type v) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [Nonempty (CompactOpenSubgroup H)]
    (Ξ σ : G → ℝ) (Z : Subgroup G) (ζ : Z →* Circle)
    (Υ δ : H → ℝ) (Y : Subgroup H) (η : Y →* Circle)
    (hΞ : ∀ x, 0 < Ξ x) (hΥ : ∀ y, 0 < Υ y) (hσ : ∀ x, 0 ≤ σ x) (hδ : ∀ y, 0 ≤ δ y),
    IsCentralHeight Z σ → IsCentralHeight Y δ →
    (∀ {W : Type w} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
      [TopologicalSpace W] [T2Space W] [IsTopologicalAddGroup W] [ContinuousSMul ℂ W]
      [LocallyConvexSpace ℝ W] (L M : Product Ξ σ Z ζ Υ δ Y η →L[ℂ] W),
      (∀ f g, L (tensor hΞ hΥ hσ hδ f g) = M (tensor hΞ hΥ hσ hδ f g)) → L = M) ∧
    ∀ (l : CentralSchwartz Ξ σ Z ζ →L[ℂ] ℂ) (m : CentralSchwartz Υ δ Y η →L[ℂ] ℂ),
      ∃! T : Product Ξ σ Z ζ Υ δ Y η →L[ℂ] ℂ, ∀ f g, T (tensor hΞ hΥ hσ hδ f g) = l f * m g

end Langlands.TraceFormula.Ordinary.CentralSchwartz
