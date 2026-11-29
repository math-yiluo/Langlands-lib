import Langlands.TraceFormula.SimpleTraceGeometricExpansionSum
import Langlands.Analysis.Local.QuotientInStages
import Langlands.Global.AdelicNormOneQuotientClosedEmbedding
import Langlands.Global.CompactDiscreteQuotientUnimodularityProof

/-! # Rational classes and centralizers on a compact left quotient -/

noncomputable section

open MeasureTheory Topology
open scoped CompactlySupported ENNReal NNReal
open Langlands.Global Langlands.QuotientIntegration

namespace Langlands.TraceFormula

section Geometry

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] (Γ : Subgroup H) [DiscreteTopology Γ]

omit [LocallyCompactSpace H] in
private theorem finite_in_compact {K : Set H} (hK : IsCompact K) :
    {r : Γ | (r : H) ∈ K}.Finite := by
  change (Subtype.val ⁻¹' K : Set Γ).Finite
  have h := Γ.tendsto_coe_cofinite_of_isDiscrete
    (SetLike.isDiscrete_iff_discreteTopology.mpr ‹DiscreteTopology Γ›) hK.compl_mem_cocompact
  rw [Filter.mem_map, Filter.mem_cofinite] at h
  simpa only [Set.preimage_compl, compl_compl] using h

/-- On a compact left quotient, a compactly supported function has finitely many
contributing rational classes. Each selected representative has a nonzero orbit function. -/
theorem exists_finite_rationalOrbitRepresentatives [CompactSpace (LeftQuotient Γ)]
    (f : H → ℂ) (hf : HasCompactSupport f) :
    ∃ (m : ℕ) (r : Fin m → Γ),
      (∀ i j, IsTwistedConjugate Γ (MonoidHom.id H) (r i : H) (r j : H) → i = j) ∧
      (∀ i, ∃ x : H, f (x⁻¹ * (r i : H) * x) ≠ 0) ∧
      ∀ q : Γ, (∃ x : H, f (x⁻¹ * (q : H) * x) ≠ 0) →
        ∃ i, IsTwistedConjugate Γ (MonoidHom.id H) (r i : H) (q : H) := by
  classical
  obtain ⟨K, hK, hcover⟩ := LeftCosetSpace.exists_isCompact_representatives Γ
  let R : Set Γ := {q | ∃ y ∈ K, f (y⁻¹ * (q : H) * y) ≠ 0}
  let V := (fun p : H × H => p.1 * p.2 * p.1⁻¹) '' (K ×ˢ tsupport f)
  have hV : IsCompact V :=
    (hK.prod hf).image ((continuous_fst.mul continuous_snd).mul continuous_fst.inv)
  have hR : R.Finite := (finite_in_compact Γ hV).subset (by
    rintro q ⟨y, hy, hf⟩
    exact ⟨(y, y⁻¹ * (q : H) * y), ⟨hy, subset_tsupport f hf⟩, by group⟩)
  let : Finite R := hR
  let s : Setoid R :=
    { r := fun a b => IsTwistedConjugate Γ (MonoidHom.id H) (a.val : H) (b.val : H)
      iseqv := ⟨fun a => IsTwistedConjugate.refl Γ _ (a.val : H),
        fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩ }
  obtain ⟨m, rep, c, hc, hrep, hfixed⟩ := exists_classRepresentatives s
  refine ⟨m, fun i => (rep i).val, ?_, ?_, ?_⟩
  · intro i j h
    rw [← hrep i, ← hrep j]
    exact hfixed _ _ h
  · intro i
    obtain ⟨y, -, hy⟩ := (rep i).property
    exact ⟨y, hy⟩
  · rintro q ⟨x, hx⟩
    obtain ⟨γ, hγ⟩ := hcover x
    let q' : Γ := γ * q * γ⁻¹
    have hsub : (γ : H)⁻¹ * (q' : H) * (γ : H) = (q : H) := by
      change (γ : H)⁻¹ * ((γ : H) * (q : H) * (γ : H)⁻¹) * (γ : H) = (q : H)
      group
    have hnonzero : f (((γ : H) * x)⁻¹ * (q' : H) * ((γ : H) * x)) ≠ 0 := by
      rw [show ((γ : H) * x)⁻¹ * (q' : H) * ((γ : H) * x) =
        x⁻¹ * ((γ : H)⁻¹ * (q' : H) * (γ : H)) * x by group, hsub]
      exact hx
    let q'' : R := ⟨q', ⟨(γ : H) * x, hγ, hnonzero⟩⟩
    exact ⟨c q'', (hc q'').trans ⟨γ, γ.property, hsub⟩⟩

/-- The intersection of a discrete cocompact subgroup with the centralizer
of one of its elements is cocompact in that centralizer. -/
theorem compactSpace_rationalCentralizer_of_compact [CompactSpace (LeftQuotient Γ)] (r : Γ) :
    CompactSpace (LeftQuotient (Γ.subgroupOf (twistedCentralizer (MonoidHom.id H) (r : H)))) := by
  classical
  obtain ⟨K, hK, hcover⟩ := LeftCosetSpace.exists_isCompact_representatives Γ
  let C := twistedCentralizer (MonoidHom.id H) (r : H)
  let D := Γ.subgroupOf C
  have hC : IsClosed (C : Set H) := isClosed_twistedCentralizer _ continuous_id _
  let V := (fun k : H => k * (r : H) * k⁻¹) '' K
  have hV : IsCompact V := hK.image ((continuous_id.mul continuous_const).mul continuous_inv)
  let R : Set Γ := {q | (q : H) ∈ V ∧ IsTwistedConjugate Γ (MonoidHom.id H) (r : H) (q : H)}
  let : Finite R := (finite_in_compact Γ hV).subset (fun _ h => h.1)
  have hconj (q : R) : ∃ z : Γ, (z : H)⁻¹ * (r : H) * (z : H) = (q.val : H) := by
    obtain ⟨z, hz, hEq⟩ := q.property.2
    exact ⟨⟨z, hz⟩, hEq⟩
  choose z hz using hconj
  let L : Set C := Subtype.val ⁻¹' ⋃ q : R, (fun k : H => (z q : H) * k) '' K
  have hL : IsCompact L := hC.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_iUnion fun q => hK.image (continuous_const.mul continuous_id))
  have hLcover : ∀ c : C, ∃ d : D, (d : C) * c ∈ L := by
    intro c
    obtain ⟨γ, hγ⟩ := hcover c.val
    let q : Γ := γ * r * γ⁻¹
    have hcomm : Commute (c : H) (r : H) := by
      have hc := c.property
      change (c : H) ∈ twistedCentralizer (MonoidHom.id H) (r : H) at hc
      rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at hc
      exact hc
    have hEq : ((γ : H) * c.val) * (r : H) * ((γ : H) * c.val)⁻¹ = (q : H) := by
      change _ = (γ : H) * r.val * (γ : H)⁻¹
      calc ((γ : H) * c.val) * (r : H) * ((γ : H) * c.val)⁻¹ =
          (γ : H) * ((c.val * r.val) * c.val⁻¹) * (γ : H)⁻¹ := by group
        _ = (γ : H) * r.val * (γ : H)⁻¹ := by
          rw [hcomm.eq, mul_assoc r.val, mul_inv_cancel, mul_one]
    let q' : R := ⟨q, ⟨(γ : H) * c.val, hγ, hEq⟩, ⟨(γ : H)⁻¹, Γ.inv_mem γ.property,
      by simp only [MonoidHom.id_apply, inv_inv, q, Subgroup.coe_mul, Subgroup.coe_inv]⟩⟩
    have hd : (z q' : H) * (γ : H) ∈ C := by
      change (z q' : H) * (γ : H) ∈ twistedCentralizer (MonoidHom.id H) (r : H)
      rw [mem_twistedCentralizer, MonoidHom.id_apply, mul_inv_rev]
      calc (γ : H)⁻¹ * (z q' : H)⁻¹ * r.val * ((z q' : H) * (γ : H)) =
          (γ : H)⁻¹ * ((z q' : H)⁻¹ * (r : H) * (z q' : H)) * (γ : H) := by group
        _ = r := by
          rw [hz q']
          change (γ : H)⁻¹ * ((γ : H) * r.val * (γ : H)⁻¹) * (γ : H) = r.val
          group
    refine ⟨⟨⟨_, hd⟩, Γ.mul_mem (z q').property γ.property⟩, Set.mem_iUnion.mpr ⟨q', ?_⟩⟩
    exact ⟨(γ : H) * c.val, hγ, (mul_assoc _ _ _).symm⟩
  have heq : leftQuotientMap D '' L = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨c, rfl⟩ := (leftQuotient_isOpenQuotientMap D).surjective q
    obtain ⟨d, hd⟩ := hLcover c
    exact ⟨(d : C) * c, hd, leftQuotientMap_subgroup_mul D d c⟩
  exact isCompact_univ_iff.mp (heq ▸ hL.image (leftQuotient_isOpenQuotientMap D).continuous)

end Geometry

end Langlands.TraceFormula
