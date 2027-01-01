import Langlands.TraceFormula.Ordinary.Products

/-! # Partial evaluation of central Schwartz functions on a product -/

noncomputable section

namespace Langlands.TraceFormula.Ordinary.CentralSchwartz

open HarishChandraSchwartz (CompactOpenSubgroup)

universe u v

section

variable {G : Type u} [Group G] [TopologicalSpace G]
  {H : Type v} [Group H] [TopologicalSpace H]

/-- The space with product majorant, sum of heights and product character. -/
abbrev Product (Ξ σ : G → ℝ) (Z : Subgroup G) (ζ : Z →* Circle)
    (Υ δ : H → ℝ) (Y : Subgroup H) (η : Y →* Circle) :=
  CentralSchwartz (fun x : G × H => Ξ x.1 * Υ x.2) (fun x => σ x.1 + δ x.2)
    (Z.prod Y) (prodCharacter ζ η)

/-- The elementary tensor, with both characters specified independently. -/
def tensor [IsTopologicalGroup G] [Nonempty (CompactOpenSubgroup G)]
    [IsTopologicalGroup H] [Nonempty (CompactOpenSubgroup H)]
    {Ξ σ : G → ℝ} {Z : Subgroup G} {ζ : Z →* Circle}
    {Υ δ : H → ℝ} {Y : Subgroup H} {η : Y →* Circle}
    (hΞ : ∀ x, 0 < Ξ x) (hΥ : ∀ y, 0 < Υ y) (hσ : ∀ x, 0 ≤ σ x) (hδ : ∀ y, 0 ≤ δ y)
    (f : CentralSchwartz Ξ σ Z ζ) (g : CentralSchwartz Υ δ Y η) : Product Ξ σ Z ζ Υ δ Y η :=
  ⟨fun p => f p.1 * g p.2, tensor_mem_centralSchwartz hΞ hΥ hσ hδ (coe_mem f) (coe_mem g)⟩

end

/-- Every continuous linear functional on the second factor acts on slices,
continuously in the product test and linearly in the functional. -/
def SliceStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Nonempty (CompactOpenSubgroup G)] (H : Type v) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [Nonempty (CompactOpenSubgroup H)]
    (Ξ σ : G → ℝ) (Z : Subgroup G) (ζ : Z →* Circle)
    (Υ δ : H → ℝ) (Y : Subgroup H) (η : Y →* Circle)
    (hΞ : ∀ x, 0 < Ξ x) (hΥ : ∀ y, 0 < Υ y) (hσ : ∀ x, 0 ≤ σ x) (hδ : ∀ y, 0 ≤ δ y),
    ∃ S : (CentralSchwartz Υ δ Y η →L[ℂ] ℂ) →ₗ[ℂ]
        Product Ξ σ Z ζ Υ δ Y η →L[ℂ] CentralSchwartz Ξ σ Z ζ,
      (∀ F x, ∃ g : CentralSchwartz Υ δ Y η, (∀ y, g y = F (x, y)) ∧ ∀ l, S l F x = l g) ∧
      ∀ l f g, S l (tensor hΞ hΥ hσ hδ f g) = l g • f

end Langlands.TraceFormula.Ordinary.CentralSchwartz
