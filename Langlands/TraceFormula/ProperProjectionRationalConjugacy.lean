import Langlands.TraceFormula.TwistedSupportCompact
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Rational conjugacy under a proper projection -/

noncomputable section

open Function Set Topology
open scoped Pointwise

namespace Langlands.TraceFormula

open Langlands.QuotientIntegration

set_option autoImplicit false

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SigmaCompactSpace H]

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] in
private theorem compact_conjugators_mod_rational {Γ : Subgroup G} {Λ : Subgroup H}
    {p : G →* H} (hp : IsProperMap p) (hΓ : Γ.map p = Λ) (δ : G)
    (hc : CompactSpace (LeftQuotient (Λ.subgroupOf
      (twistedCentralizer (MonoidHom.id H) (p δ)))))
    (ho : IsClosed (TwistedOrbit (ContinuousMulEquiv.refl H) (p δ)))
    {K : Set G} (hK : IsCompact K) :
    ∃ L : Set G, IsCompact L ∧
      ∀ x : G, x⁻¹ * δ * x ∈ K → ∃ g ∈ Γ, ∃ y ∈ L, x = g * y := by
  obtain ⟨L, hL, hLift⟩ := exists_isCompact_twistedConj_mem Λ (ContinuousMulEquiv.refl H)
    (p δ) hc ho (hK.image hp.continuous)
  refine ⟨p ⁻¹' L, hp.isCompact_preimage hL, ?_⟩
  intro x hx
  have hx' : twistedConj (ContinuousMulEquiv.refl H) (p x) (p δ) ∈ p '' K := by
    refine ⟨x⁻¹ * δ * x, hx, ?_⟩
    simp only [twistedConj_apply, ContinuousMulEquiv.refl_apply, map_mul, map_inv]
  obtain ⟨b, hb, z, hz, hxz⟩ := hLift (p x) hx'
  rw [← hΓ] at hb
  obtain ⟨g, hg, rfl⟩ := hb
  refine ⟨g, hg, g⁻¹ * x, ?_, by group⟩
  change p (g⁻¹ * x) ∈ L
  rwa [map_mul, map_inv, hxz, inv_mul_cancel_left]

omit [LocallyCompactSpace G] in
private theorem compact_conjugators_mod_rational_centralizer
    (Γ : Subgroup G) [DiscreteTopology Γ] {δ : G} (hδ : δ ∈ Γ)
    {K L : Set G} (hK : IsCompact K) (hL : IsCompact L)
    (hBound : ∀ x : G, x⁻¹ * δ * x ∈ K → ∃ g ∈ Γ, ∃ y ∈ L, x = g * y) :
    ∃ M : Set G, IsCompact M ∧ ∀ x : G, x⁻¹ * δ * x ∈ K →
      ∃ c ∈ Γ, c ∈ twistedCentralizer (MonoidHom.id G) δ ∧
        ∃ y ∈ M, x = c * y := by
  classical
  let S : Set Γ := {z | (z : G) ∈ L * K * L⁻¹ ∧ ∃ g : Γ, g⁻¹ * ⟨δ, hδ⟩ * g = z}
  have hClosed : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have hFinite : S.Finite :=
    (hClosed.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((hL.mul hK).mul hL.inv)).finite_of_discrete.subset fun _ hz => hz.1
  let : Finite S := hFinite.to_subtype
  choose rep hRep using fun z : S => z.property.2
  let R : Set G := range (fun z : S => (rep z : G))
  refine ⟨R * L, (finite_range _).isCompact.mul hL, ?_⟩
  intro x hx
  obtain ⟨g, hg, y, hy, rfl⟩ := hBound x hx
  let z : Γ := ⟨g⁻¹ * δ * g, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hg) hδ) hg⟩
  have hz : (z : G) ∈ L * K * L⁻¹ := by
    have hmem := mul_mem_mul (mul_mem_mul hy hx) (show y⁻¹ ∈ L⁻¹ by simpa using hy)
    convert hmem using 1
    change g⁻¹ * δ * g = y * ((g * y)⁻¹ * δ * (g * y)) * y⁻¹
    group
  let i : S := ⟨z, hz, ⟨⟨g, hg⟩, rfl⟩⟩
  let b : G := rep i
  have hgb : b⁻¹ * δ * b = g⁻¹ * δ * g :=
    congrArg (fun z : Γ => (z : G)) (hRep i)
  refine ⟨g * b⁻¹, Γ.mul_mem hg (Γ.inv_mem (rep i).property), ?_,
    b * y, mul_mem_mul ⟨i, rfl⟩ hy, by group⟩
  change (g * b⁻¹)⁻¹ * δ * (g * b⁻¹) = δ
  calc
    (g * b⁻¹)⁻¹ * δ * (g * b⁻¹) = b * (g⁻¹ * δ * g) * b⁻¹ := by group
    _ = δ := by rw [← hgb]; group

/-- In a proper projection of locally compact groups, closedness of the conjugacy orbit
and compactness of the rational centralizer quotient ascend for an element in a discrete
subgroup that maps onto the rational subgroup in the target. -/
theorem rationalConjugacyGeometry_of_isProperMap {Γ : Subgroup G} [DiscreteTopology Γ]
    {Λ : Subgroup H} {p : G →* H} (hp : IsProperMap p) (hΓ : Γ.map p = Λ)
    {δ : G} (hδ : δ ∈ Γ)
    (hc : CompactSpace (LeftQuotient (Λ.subgroupOf
      (twistedCentralizer (MonoidHom.id H) (p δ)))))
    (ho : IsClosed (TwistedOrbit (ContinuousMulEquiv.refl H) (p δ))) :
    CompactSpace (LeftQuotient (Γ.subgroupOf (twistedCentralizer (MonoidHom.id G) δ))) ∧
      IsClosed (TwistedOrbit (ContinuousMulEquiv.refl G) δ) := by
  let C := twistedCentralizer (MonoidHom.id G) δ
  have hClosedC : IsClosed (C : Set G) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  have hReps {K : Set G} (hK : IsCompact K) :
      ∃ M : Set G, IsCompact M ∧ ∀ x : G, x⁻¹ * δ * x ∈ K →
        ∃ c ∈ Γ, c ∈ C ∧ ∃ y ∈ M, x = c * y := by
    obtain ⟨L, hL, hBound⟩ := compact_conjugators_mod_rational hp hΓ δ hc ho hK
    exact compact_conjugators_mod_rational_centralizer Γ hδ hK hL hBound
  constructor
  · change CompactSpace (LeftQuotient (Γ.subgroupOf C))
    obtain ⟨M, hM, hRep⟩ := hReps (isCompact_singleton (x := δ))
    let q := leftQuotientMap (Γ.subgroupOf C)
    have hq := leftQuotient_isOpenQuotientMap (Γ.subgroupOf C)
    refine ⟨?_⟩
    have hImage : q '' (Subtype.val ⁻¹' M) = univ := by
      apply eq_univ_of_forall
      intro z
      obtain ⟨x, rfl⟩ := hq.surjective z
      have hx : (x : G)⁻¹ * δ * x = δ := x.property
      obtain ⟨c, hΓc, hCc, y, hyM, hxy⟩ := hRep x (by rw [hx, mem_singleton_iff])
      have hyC : y ∈ C := by
        rw [← inv_mul_cancel_left c y, ← hxy]
        exact C.mul_mem (C.inv_mem hCc) x.property
      refine ⟨⟨y, hyC⟩, hyM, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
      apply Subgroup.mem_subgroupOf.mpr
      change (x : G) * y⁻¹ ∈ Γ
      rw [hxy, mul_assoc, mul_inv_cancel, mul_one]
      exact hΓc
    rw [← hImage]
    exact (hClosedC.isClosedEmbedding_subtypeVal.isCompact_preimage hM).image hq.continuous
  · let o := twistedOrbitFunction (MonoidHom.id G) δ id
    have hq := leftQuotient_isOpenQuotientMap C
    have hoCont : Continuous o := by
      apply hq.continuous_comp_iff.mp
      change Continuous (fun x : G => x⁻¹ * δ * x)
      exact (continuous_inv.mul continuous_const).mul continuous_id
    have hoProper : IsProperMap o := isProperMap_iff_isCompact_preimage.mpr ⟨hoCont, by
      intro K hK
      obtain ⟨M, hM, hRep⟩ := hReps hK
      apply (hM.image hq.continuous).of_isClosed_subset (hK.isClosed.preimage hoCont)
      intro z hz
      obtain ⟨x, rfl⟩ := hq.surjective z
      obtain ⟨c, _, hc, y, hy, hxy⟩ := hRep x hz
      refine ⟨y, hy, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
      rw [hxy, mul_assoc, mul_inv_cancel, mul_one]
      exact hc⟩
    have hImage : TwistedOrbit (ContinuousMulEquiv.refl G) δ = o '' univ := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨leftQuotientMap C x, mem_univ _, rfl⟩
      · rintro ⟨z, _, rfl⟩
        obtain ⟨x, rfl⟩ := hq.surjective z
        exact ⟨x, rfl⟩
    rw [hImage]
    exact hoProper.isClosedMap _ isClosed_univ

end Langlands.TraceFormula
