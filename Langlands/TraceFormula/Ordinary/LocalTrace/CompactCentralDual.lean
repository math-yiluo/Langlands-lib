import Langlands.Stabilization.Local.CompactExtensionProof
import Langlands.TraceFormula.Ordinary.Nonarchimedean

/-! # The unitary dual at fixed central character for a compact abelian quotient -/

noncomputable section
set_option autoImplicit false

open Langlands.HarmonicAnalysis.CompactQuotientCharacters

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.CompactTorus

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Z : Subgroup G) (ζ : Z →* Circle)

/-- The graph subgroup of the central character. -/
def graph : Subgroup (G × Circle) := (Z.subtype.prod ζ).range

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mem_graph (p : G × Circle) : p ∈ graph Z ζ ↔ ∃ z : Z, (z.val, ζ z) = p :=
  Iff.rfl

omit [IsTopologicalGroup G] in
theorem isClosed_graph (hZ : IsClosed (Z : Set G)) (hζ : Continuous ζ) :
    IsClosed (graph Z ζ : Set (G × Circle)) := by
  have h := (hZ.isClosedEmbedding_subtypeVal.prodMap
    (Topology.IsClosedEmbedding.id (X := Circle))).isClosedMap _ hζ.isClosed_graph
  convert h using 1
  ext p
  rw [SetLike.mem_coe, mem_graph]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z, ζ z), rfl, rfl⟩
  · rintro ⟨⟨z, t⟩, ht, rfl⟩
    change ζ z = t at ht
    subst t
    exact ⟨z, rfl⟩

variable [LocallyCompactSpace G] [CompactSpace (G ⧸ Z)]

/-- Compact representatives downstairs lift to compact representatives for the
quotient of `G × Circle` by the graph. -/
theorem compact_pushout : CompactSpace ((G × Circle) ⧸ graph Z ζ) := by
  obtain ⟨C, hC, hcov⟩ := CentralCharacterTestSupport.exists_isCompact_image_superset
    (Z := Z) (isCompact_univ (X := G ⧸ Z))
  have h := (hC.prod (isCompact_univ (X := Circle))).image
    (QuotientGroup.continuous_mk (N := graph Z ζ))
  refine ⟨h.of_isClosed_subset isClosed_univ ?_⟩
  intro q _
  obtain ⟨⟨g,t⟩, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨c, hc, he⟩ := hcov (Set.mem_univ (QuotientGroup.mk g : G ⧸ Z))
  let z : Z := ⟨c⁻¹ * g, QuotientGroup.eq.mp he⟩
  refine ⟨(c, t / ζ z), ⟨hc, Set.mem_univ _⟩, QuotientGroup.eq.mpr ?_⟩
  rw [mem_graph]
  refine ⟨z, Prod.ext rfl ?_⟩
  change ζ z = (t / ζ z)⁻¹ * t
  rw [inv_div, div_mul_cancel]

/-- Every continuous central character extends in the compact quotient case. -/
theorem exists_extension (hZ : IsClosed (Z : Set G)) (hζ : Continuous ζ) :
    ∃ ω : PontryaginDual G, ∀ z : Z, ω z.val = ζ z := by
  let P := (G × Circle) ⧸ graph Z ζ
  let _ := compact_pushout Z ζ
  let _ := isClosed_graph Z ζ hZ hζ
  let i : Circle →ₜ* P := {
    toFun := fun c => QuotientGroup.mk ((1 : G), c)
    map_one' := rfl
    map_mul' := fun c d => by
      change QuotientGroup.mk ((1 : G), c * d) =
        (QuotientGroup.mk (((1 : G), c) * (1, d)) : P)
      simp
    continuous_toFun := QuotientGroup.continuous_mk.comp (continuous_const.prodMk continuous_id) }
  have hi : ∀ c : Circle, i c = 1 → c = 1 := by
    intro c hc
    obtain ⟨z, hz⟩ := (mem_graph Z ζ (1, c)).mp ((QuotientGroup.eq_one_iff _).mp hc)
    have hz1 : z = 1 := Subtype.ext (congrArg Prod.fst hz)
    subst z
    exact (congrArg Prod.snd hz).symm.trans (map_one ζ)
  let H := (PontryaginDual.map i).toMonoidHom.range
  have hid : (ContinuousMonoidHom.id Circle : PontryaginDual Circle) ∈ H := by
    rw [show H = ⊤ from ?_]
    · exact Subgroup.mem_top _
    apply HarmonicAnalysis.CompactCharacterCompleteness.eq_top_of_separates
    intro c d hcd
    have hne : i (c / d) ≠ 1 := fun e => hcd (div_eq_one.mp (hi _ e))
    obtain ⟨ψ, hψ⟩ := Stabilization.Local.CompactExtension.separates _ hne
    refine ⟨⟨PontryaginDual.map i ψ, ψ, rfl⟩, fun e => hψ ?_⟩
    rw [map_div, map_div]
    exact div_eq_one.mpr e
  obtain ⟨ψ, hψ⟩ := hid
  have hψi (c : Circle) : ψ (i c) = c :=
    congrArg (fun χ : PontryaginDual Circle => χ c) hψ
  let j : G →ₜ* P := {
    toFun := fun g => QuotientGroup.mk (g, (1 : Circle))
    map_one' := rfl
    map_mul' := fun g h => by
      change QuotientGroup.mk (g * h, (1 : Circle)) =
        (QuotientGroup.mk ((g, (1 : Circle)) * (h, 1)) : P)
      simp
    continuous_toFun := QuotientGroup.continuous_mk.comp (continuous_id.prodMk continuous_const) }
  refine ⟨(PontryaginDual.map j ψ)⁻¹, fun z => ?_⟩
  change (ψ (j z.val))⁻¹ = ζ z
  have hz : j z.val * i (ζ z) = 1 := by
    change (QuotientGroup.mk ((z.val, (1 : Circle)) * (1, ζ z)) : P) = 1
    rw [QuotientGroup.eq_one_iff, mem_graph]
    exact ⟨z, by simp⟩
  have he := congrArg ψ hz
  rw [map_mul, hψi, map_one] at he
  exact inv_eq_of_mul_eq_one_right he

/-- All continuous unitary characters of `G` restricting to `ζ`. -/
abbrev Param := {τ : PontryaginDual G // ∀ z : Z, τ z.val = ζ z}

/-- Translation by a fixed extension identifies the quotient dual with the
central fibre. -/
def parameters (ω : Param Z ζ) : PontryaginDual (G ⧸ Z) ≃ Param Z ζ where
  toFun χ := ⟨ω.val * PontryaginDual.map
    (⟨QuotientGroup.mk' Z, QuotientGroup.continuous_mk⟩ : G →ₜ* G ⧸ Z) χ, by
      intro z
      change ω.val z.val * χ (QuotientGroup.mk z.val) = ζ z
      rw [ω.property, (QuotientGroup.eq_one_iff _).mpr z.property, map_one, mul_one]⟩
  invFun τ := descend Z (ω.val⁻¹ * τ.val) (by
    intro g hg
    change (ω.val g)⁻¹ * τ.val g = 1
    exact inv_mul_eq_one.mpr ((ω.property ⟨g, hg⟩).trans (τ.property ⟨g, hg⟩).symm))
  left_inv χ := by
    apply PontryaginDual.ext
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change (ω.val g)⁻¹ * (ω.val g * χ (QuotientGroup.mk g)) = _
    rw [inv_mul_cancel_left]
  right_inv τ := by
    apply Subtype.ext
    apply PontryaginDual.ext
    intro g
    change ω.val g * ((ω.val g)⁻¹ * τ.val g) = τ.val g
    rw [mul_inv_cancel_left]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [CompactSpace (G ⧸ Z)] in
theorem parameters_apply (ω : Param Z ζ) (χ : PontryaginDual (G ⧸ Z)) (g : G) :
    (parameters Z ζ ω χ).val g = ω.val g * χ (QuotientGroup.mk g) := rfl

end Langlands.TraceFormula.Ordinary.LocalTrace.CompactTorus
