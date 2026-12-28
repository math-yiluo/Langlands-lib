import Langlands.Stabilization.TwistedElliptic.TraceDensityInsertion
import Langlands.Stabilization.TwistedElliptic.TraceDensityOutside

/-! # A common scalar for comparisons preserving the one-place measures -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {F : Type u} [Field F] [NumberField F]
  {H J : GroupScheme (Spec (CommRingCat.of F))}
  {S : Subgroup (AdelicGroupPoints F H)} {T : Subgroup (AdelicGroupPoints F J)}
  {s t : Finset (Place F)} {p : Place F}
  {m : Measure S} {n : Measure T}
  {dm : ∀ p, Measure (atOnly S p)} {dn : ∀ p, Measure (atOnly T p)}

namespace OutsideEquiv

variable (e : OutsideEquiv S T s)

/-- The prescribed one-place measures correspond at every place where the
comparison is defined. -/
def PreservesSlices (dm : ∀ p, Measure (atOnly S p)) (dn : ∀ p, Measure (atOnly T p)) : Prop :=
  ∀ (p : Place F) (hp : p ∉ s) (A : Set (atOnly S p)),
    (dm p A).toReal = (dn p (e.single hp '' A)).toReal

theorem restrict_self : (e.restrict (Finset.Subset.refl s)).equiv = e.equiv := by
  ext x : 1
  apply Subtype.ext
  rw [restrict_val]
  rfl

theorem PreservesSlices.restrict {e : OutsideEquiv S T s} (he : e.PreservesSlices dm dn)
    (hst : s ⊆ t) : (e.restrict hst).PreservesSlices dm dn := by
  intro p hp A
  rw [restrict_single]
  exact he p _ A

variable [DecidableEq (Place F)]

theorem image_insertSlice (hp : p ∉ s) (C : Set (outside S (insert p s)))
    (A : Set (atOnly S p)) :
    e.equiv '' insertSlice s p C A = insertSlice s p
      ((e.restrict (Finset.subset_insert p s)).equiv '' C) (e.single hp '' A) := by
  let h := Finset.subset_insert p s
  have hmul (c : outside S (insert p s)) (a : atOnly S p) :
      (e.equiv (Subgroup.inclusion (outside_anti h) c *
        Subgroup.inclusion (atOnly_le_outside hp) a)).val =
      ((e.restrict h).equiv c).val * (e.single hp a).val := by
    rw [map_mul, Subgroup.coe_mul, restrict_val, single_val]
  ext y
  constructor
  · rintro ⟨x, ⟨c, hc, a, ha, hx⟩, rfl⟩
    refine ⟨_, ⟨c, hc, rfl⟩, _, ⟨a, ha, rfl⟩, ?_⟩
    have heq : x = Subgroup.inclusion (outside_anti h) c *
        Subgroup.inclusion (atOnly_le_outside hp) a := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, Subgroup.coe_inclusion, Subgroup.coe_inclusion, hx]
    rw [heq]
    exact hmul c a
  · rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨a, ha, rfl⟩, hy⟩
    refine ⟨Subgroup.inclusion (outside_anti h) c * Subgroup.inclusion (atOnly_le_outside hp) a,
      ⟨c, hc, a, ha, ?_⟩, Subtype.ext ((hmul c a).trans hy.symm)⟩
    rw [Subgroup.coe_mul, Subgroup.coe_inclusion, Subgroup.coe_inclusion]

end OutsideEquiv

namespace BoxMeasures

variable (b : BoxMeasures m dm) (d : BoxMeasures n dn)

/-- Scaling of the outside factors in the direction of the mass quotient. -/
def Scales (f : outside S s ≃ₜ* outside T s) (c : ℝ) : Prop :=
  ∀ A : Set (outside S s), (b.away s A).toReal = c * (d.away s (f '' A)).toReal

variable [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]

omit [LocallyOfFiniteType H.X.hom] in
theorem exists_scales (f : outside S s ≃ₜ* outside T s) :
    ∃ c : ℝ, 0 < c ∧ b.Scales d f c := by
  have := AdelicGroupPoints.secondCountableTopology F J
  have : SecondCountableTopology (outside T s) :=
    (isClosed_outside d.closed s).isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have : LocallyCompactSpace (outside T s) := (isClosed_outside d.closed s).locallyCompactSpace
  have := b.away_haar s
  have := d.away_haar s
  let c := Measure.haarScalarFactor ((b.away s).map f) (d.away s)
  have hc : 0 < c := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have he : (b.away s).map f = c • d.away s := Measure.isMulLeftInvariant_eq_smul _ _
  refine ⟨c, hc, fun A => ?_⟩
  have hm : MeasurableEmbedding f := f.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← Set.preimage_image_eq A f.injective, ← hm.map_apply, he, Measure.smul_apply,
    ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul, Set.preimage_image_eq A f.injective]

variable {b d} {c : ℝ} {e : OutsideEquiv S T s}

theorem Scales.insert [DecidableEq (Place F)] (h : b.Scales d e.equiv c)
    (he : e.PreservesSlices dm dn) (hp : p ∉ s) :
    b.Scales d (e.restrict (Finset.subset_insert p s)).equiv c := by
  have : LocallyCompactSpace (atOnly S p) := (isClosed_atOnly b.closed p).locallyCompactSpace
  have := b.slice_haar p
  obtain ⟨A, hA, ha⟩ := (compact_basis_nhds (1 : atOnly S p)).ex_mem
  have hpos := mass_pos_of_compact_nhds (dm p) ha hA
  intro C
  have h' := h (insertSlice s p C A)
  rw [b.away_insert hp, e.image_insertSlice hp, d.away_insert hp, ← he p hp A, ← mul_assoc] at h'
  exact mul_right_cancel₀ hpos.ne' h'

theorem Scales.restrict (h : b.Scales d e.equiv c) (he : e.PreservesSlices dm dn)
    (hst : s ⊆ t) : b.Scales d (e.restrict hst).equiv c := by
  classical
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases ht : s = t
    · subst t
      rw [e.restrict_self]
      exact h
    obtain ⟨p, hpt, hps⟩ := Finset.exists_of_ssubset ⟨hst, fun hts => ht (Finset.Subset.antisymm hst hts)⟩
    have hsub : s ⊆ t.erase p := Finset.subset_erase.mpr ⟨hst, hps⟩
    have h' := (ih _ (Finset.erase_ssubset hpt) hsub).insert (he.restrict hsub)
      (Finset.notMem_erase p t)
    rw [OutsideEquiv.restrict_trans] at h'
    have haux : ∀ (v : Finset (Place F)) (hv : s ⊆ v), v = t →
        b.Scales d (e.restrict hv).equiv c → b.Scales d (e.restrict hst).equiv c := by
      rintro _ _ rfl h''
      exact h''
    exact haux _ _ (Finset.insert_erase hpt) h'

theorem Scales.unique {f : OutsideEquiv S T t} {k : ℝ}
    (h : b.Scales d e.equiv c) (he : e.PreservesSlices dm dn)
    (h' : b.Scales d f.equiv k) (hf : f.PreservesSlices dm dn) : c = k := by
  obtain ⟨C, hC, hc⟩ := (compact_basis_nhds (1 : AdelicGroupPoints F H)).ex_mem
  obtain ⟨D, hD, hd⟩ := (compact_basis_nhds (1 : AdelicGroupPoints F J)).ex_mem
  obtain ⟨u, ⟨hs, ht⟩, h₁, h₂⟩ := ((eventually_ge_atTop s |>.and (eventually_ge_atTop t)).and
    ((e.eventually_image b.closed d.closed hc hC hd hD).and
      (f.eventually_image b.closed d.closed hc hC hd hD))).exists
  have h₃ := h.restrict he hs (Subtype.val ⁻¹' C)
  have h₄ := h'.restrict hf ht (Subtype.val ⁻¹' C)
  rw [h₁ hs] at h₃
  rw [h₂ ht] at h₄
  have := d.away_haar u
  have hc' := (isClosed_outside d.closed u).isClosedEmbedding_subtypeVal.isCompact_preimage hd
  have hn : (Subtype.val : outside T u → _) ⁻¹' D ∈ 𝓝 1 :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hD
  exact mul_right_cancel₀ (mass_pos_of_compact_nhds (d.away u) hc' hn).ne' (h₃.symm.trans h₄)

/-- All support-preserving comparisons compatible with the one-place
measures have the same positive outside scalar. -/
theorem exists_common_scalar (b : BoxMeasures m dm) (d : BoxMeasures n dn) :
    ∃ c : ℝ, 0 < c ∧ ∀ (s : Finset (Place F)) (e : OutsideEquiv S T s),
      e.PreservesSlices dm dn → b.Scales d e.equiv c := by
  by_cases h : ∃ (s : Finset (Place F)) (e : OutsideEquiv S T s), e.PreservesSlices dm dn
  · obtain ⟨s, e, he⟩ := h
    obtain ⟨c, hc, hm⟩ := b.exists_scales d e.equiv
    refine ⟨c, hc, fun t f hf => ?_⟩
    obtain ⟨k, _, hk⟩ := b.exists_scales d f.equiv
    rwa [hm.unique he hk hf]
  · exact ⟨1, one_pos, fun s e he => False.elim (h ⟨s, e, he⟩)⟩

omit [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom] in
/-- The local mass ratios determine the global box limit once the outside
measures correspond up to the scalar `c`. -/
theorem Scales.tendsto_box_ratio {f : outside S s ≃ₜ* outside T s} (h : b.Scales d f c)
    {C : Set (outside S s)} (hc : IsCompact C) (hC : C ∈ 𝓝 1)
    (U : Place F → ℝ → Set (AdelicGroupPoints F H)) (V : Place F → ℝ → Set (AdelicGroupPoints F J))
    (a : Place F → ℝ) (hU : ∀ p ∈ s, ∀ r, U p r ⊆ atOnly S p)
    (hV : ∀ p ∈ s, ∀ r, V p r ⊆ atOnly T p)
    (hL : ∀ p ∈ s, Tendsto (fun r => sliceMass dm p (U p r) / sliceMass dn p (V p r))
      (𝓝[>] 0) (𝓝 (a p))) :
    Tendsto (fun r => ((m.map Subtype.val) (box s (Subtype.val '' C) U r)).toReal /
      ((n.map Subtype.val) (box s (Subtype.val '' (f '' C)) V r)).toReal)
      (𝓝[>] 0) (𝓝 (c * ∏ p ∈ s, a p)) := by
  have := d.away_haar s
  have hn : f '' C ∈ 𝓝 (1 : outside T s) := by
    rw [← map_one f]
    exact f.toHomeomorph.isOpenMap.image_mem_nhds hC
  have hp : 0 < (d.away s (f '' C)).toReal := mass_pos_of_compact_nhds (d.away s) (hc.image f.continuous) hn
  have hl : Tendsto (fun r => ∏ p ∈ s, sliceMass dm p (U p r) / sliceMass dn p (V p r))
      (𝓝[>] 0) (𝓝 (∏ p ∈ s, a p)) := tendsto_finsetProd s hL
  refine (hl.const_mul c).congr fun r => ?_
  rw [b.formula _ _ _ _ (fun p hp => hU p hp r), d.formula _ _ _ _ (fun p hp => hV p hp r),
    h C, Finset.prod_div_distrib, mul_div_mul_comm, mul_div_cancel_right₀ _ hp.ne']

end BoxMeasures
end Langlands.Stabilization.TwistedElliptic.TraceDensity
