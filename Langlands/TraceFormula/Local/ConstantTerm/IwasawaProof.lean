import Langlands.TraceFormula.Local.ConstantTerm.Iwasawa

/-! # Existence, uniqueness and scaling of the measure on `U × K` -/

noncomputable section

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal ENNReal

universe u v

namespace IwasawaChart

variable {G : Type u} [Group G] [TopologicalSpace G] {M : Type v} [Group M] [TopologicalSpace M]
  (C : IwasawaChart G M)

/-- The coordinates `(m, u) ↦ i(m) u` on the parabolic subgroup. -/
def leviMap (q : M × C.U) : G := C.i q.1 * q.2.val

theorem conj_inv_mem (m : M) {u : G} (hu : u ∈ C.U) : (C.i m)⁻¹ * u * C.i m ∈ C.U := by
  have h := C.normal m⁻¹ u hu
  simpa [map_inv] using h

/-- The parabolic subgroup `P = i(M) U`. -/
def P : Subgroup G where
  carrier := Set.range C.leviMap
  mul_mem' := by
    rintro _ _ ⟨⟨m, u⟩, rfl⟩ ⟨⟨m', u'⟩, rfl⟩
    refine ⟨⟨m * m', ⟨(C.i m')⁻¹ * u.val * C.i m', C.conj_inv_mem m' u.2⟩ * u'⟩, ?_⟩
    simp only [leviMap, map_mul, Subgroup.coe_mul]
    group
  one_mem' := ⟨⟨1, 1⟩, by simp [leviMap]⟩
  inv_mem' := by
    rintro _ ⟨⟨m, u⟩, rfl⟩
    refine ⟨⟨m⁻¹, ⟨C.i m * u.val⁻¹ * (C.i m)⁻¹, C.normal m _ (inv_mem u.2)⟩⟩, ?_⟩
    simp only [leviMap, map_inv]
    group

theorem leviMap_mem (q : M × C.U) : C.leviMap q ∈ C.P := ⟨q, rfl⟩

theorem isClosed_P : IsClosed (C.P : Set G) := C.levi.isClosed_range

/-- The coordinates `M × U ≃ₜ P`. -/
def leviHomeomorph : M × C.U ≃ₜ C.P :=
  (C.levi.isEmbedding.codRestrict (C.P : Set G) C.leviMap_mem).toHomeomorphOfSurjective
    (by rintro ⟨_, q, rfl⟩; exact ⟨q, rfl⟩)

@[simp] theorem leviHomeomorph_apply (q : M × C.U) :
    (C.leviHomeomorph q : G) = C.i q.1 * q.2.val := rfl

theorem factor_P (g : G) : ∃ p ∈ C.P, ∃ k ∈ C.K, g = p * k := by
  obtain ⟨m, u, hu, k, hk, rfl⟩ := C.factor g
  exact ⟨C.i m * u, ⟨(m, ⟨u, hu⟩), rfl⟩, k, hk, rfl⟩

/-- The conjugate `i(m)⁻¹ u₀ i(m) ∈ U`. -/
def conjU (u₀ : C.U) (m : M) : C.U := ⟨(C.i m)⁻¹ * u₀.val * C.i m, C.conj_inv_mem m u₀.2⟩

theorem leviHomeomorph_mul (m₀ : M) (u₀ : C.U) (q : M × C.U) :
    C.leviHomeomorph (m₀, u₀) * C.leviHomeomorph q =
      C.leviHomeomorph (m₀ * q.1, C.conjU u₀ q.1 * q.2) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, leviHomeomorph_apply, conjU, map_mul]
  group

theorem continuous_conjU [IsTopologicalGroup G] (u₀ : C.U) : Continuous (C.conjU u₀) :=
  Continuous.subtype_mk (((map_continuous C.i).inv.mul continuous_const).mul
    (map_continuous C.i)) _

theorem continuous_iwasawaMap [IsTopologicalGroup G] : Continuous C.iwasawaMap :=
  (((map_continuous C.i).comp continuous_fst).mul
    (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).mul
    (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))

end IwasawaChart

section Measure

namespace IwasawaChart

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {M : Type v} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  (C : IwasawaChart G M)

instance locallyCompactSpaceP : LocallyCompactSpace C.P := C.isClosed_P.locallyCompactSpace

instance secondCountableTopologyU : SecondCountableTopology C.U :=
  inferInstanceAs (SecondCountableTopology (C.U : Set G))

instance secondCountableTopologyK : SecondCountableTopology C.K :=
  inferInstanceAs (SecondCountableTopology (C.K : Set G))

instance secondCountableTopologyP : SecondCountableTopology C.P :=
  inferInstanceAs (SecondCountableTopology (C.P : Set G))

instance borelSpaceU : BorelSpace C.U := inferInstanceAs (BorelSpace (C.U : Set G))

instance borelSpaceK : BorelSpace C.K := inferInstanceAs (BorelSpace (C.K : Set G))

instance borelSpaceP : BorelSpace C.P := inferInstanceAs (BorelSpace (C.P : Set G))

omit [T2Space G] in
/-- In the coordinates `(m, u) ↦ i(m) u`, the product of left Haar measures on `M` and `U` is a
left-invariant measure on `P`. -/
theorem isMulLeftInvariant_levi (dm : Measure M) [dm.IsHaarMeasure] (du : Measure C.U)
    [du.IsHaarMeasure] : IsMulLeftInvariant ((dm.prod du).map C.leviHomeomorph) := by
  constructor
  intro p₀
  obtain ⟨⟨m₀, u₀⟩, rfl⟩ := C.leviHomeomorph.surjective p₀
  have hT : MeasurePreserving (fun q : M × C.U => (m₀ * q.1, C.conjU u₀ q.1 * q.2))
      (dm.prod du) (dm.prod du) := by
    refine (measurePreserving_mul_left dm m₀).skew_product
      (g := fun m u => C.conjU u₀ m * u) ?_ ?_
    · exact (((C.continuous_conjU u₀).comp continuous_fst).mul continuous_snd).measurable
    · exact Filter.Eventually.of_forall fun m => map_mul_left_eq_self du _
  have he : Measurable C.leviHomeomorph := C.leviHomeomorph.continuous.measurable
  have hcomp : (fun p => C.leviHomeomorph (m₀, u₀) * p) ∘ C.leviHomeomorph =
      C.leviHomeomorph ∘ (fun q : M × C.U => (m₀ * q.1, C.conjU u₀ q.1 * q.2)) :=
    funext fun q => C.leviHomeomorph_mul m₀ u₀ q
  have hg : Measurable fun p : C.P => C.leviHomeomorph (m₀, u₀) * p :=
    (continuous_const.mul continuous_id).measurable
  rw [Measure.map_map hg he, hcomp,
    ← Measure.map_map he hT.measurable, hT.map_eq]

/-- In the coordinates `(m, u) ↦ i(m) u`, the product of left Haar measures on `M` and `U` is a
left Haar measure on `P`. -/
theorem isHaarMeasure_levi (dm : Measure M) [dm.IsHaarMeasure] (du : Measure C.U)
    [du.IsHaarMeasure] : IsHaarMeasure ((dm.prod du).map C.leviHomeomorph) := by
  have hinv := C.isMulLeftInvariant_levi dm du
  have hpos : IsOpenPosMeasure ((dm.prod du).map C.leviHomeomorph) :=
    C.leviHomeomorph.continuous.isOpenPosMeasure_map C.leviHomeomorph.surjective
  have hfin : IsFiniteMeasureOnCompacts ((dm.prod du).map C.leviHomeomorph) := by
    constructor
    intro L hL
    rw [Measure.map_apply C.leviHomeomorph.continuous.measurable hL.isClosed.measurableSet]
    exact ((C.leviHomeomorph.isCompact_preimage).2 hL).measure_lt_top
  exact
    { toIsFiniteMeasureOnCompacts := hfin
      toIsMulLeftInvariant := hinv
      toIsOpenPosMeasure := hpos }

/-- Some product of Haar measures on `U` and `K` satisfies the Iwasawa formula. -/
theorem exists_productHaar (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M)
    [dm.IsHaarMeasure] : ∃ ν, C.IsProductHaar ν ∧ C.IsIwasawaMeasure dg dm ν := by
  let du : Measure C.U := haar
  let dk : Measure C.K := haar
  have := C.isHaarMeasure_levi dm du
  obtain ⟨c, hc, hdg⟩ := Langlands.CompactFactorization.exists_pos_eq_smul_map_mul_prod dg C.P
    C.isClosed_P C.K C.compact C.factor_P ((dm.prod du).map C.leviHomeomorph) dk
  have : (c • du).IsHaarMeasure := IsHaarMeasure.nnreal_smul _ hc.ne'
  refine ⟨(c • du).prod dk, ⟨c • du, inferInstance, dk, inferInstance, rfl⟩, ?_⟩
  have he : Measurable C.leviHomeomorph := C.leviHomeomorph.continuous.measurable
  have h1 : ((dm.prod du).map C.leviHomeomorph).prod dk =
      ((dm.prod du).prod dk).map (Prod.map C.leviHomeomorph id) := by
    rw [← map_prod_map _ _ he measurable_id, Measure.map_id]
  have hmul : Measurable fun p : C.P × C.K => (p.1 : G) * p.2 :=
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)).measurable
  rw [IsIwasawaMeasure, hdg, prod_smul_left, Measure.prod_smul_right, Measure.map_smul _ C.continuous_iwasawaMap.aemeasurable, h1,
    Measure.map_map hmul (he.prodMap measurable_id), ← prodAssoc_prod,
    Measure.map_map C.continuous_iwasawaMap.measurable MeasurableEquiv.prodAssoc.measurable]
  rfl

omit [IsTopologicalGroup M] [LocallyCompactSpace M] [SecondCountableTopology M] in
/-- Uniqueness: two products of Haar measures satisfying the Iwasawa formula coincide. -/
theorem eq_of_isIwasawaMeasure (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M)
    [dm.IsHaarMeasure] {ν₁ ν₂ : Measure (C.U × C.K)} (h₁ : C.IsProductHaar ν₁)
    (h₂ : C.IsProductHaar ν₂) (hν₁ : C.IsIwasawaMeasure dg dm ν₁)
    (hν₂ : C.IsIwasawaMeasure dg dm ν₂) : ν₁ = ν₂ := by
  obtain ⟨du₁, _, dk₁, _, rfl⟩ := h₁
  obtain ⟨du₂, _, dk₂, _, rfl⟩ := h₂
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, du₁ = a • du₂ := ⟨_, isMulLeftInvariant_eq_smul du₁ du₂⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ≥0, dk₁ = b • dk₂ := ⟨_, isMulLeftInvariant_eq_smul dk₁ dk₂⟩
  have hprod : du₁.prod dk₁ = (a * b) • du₂.prod dk₂ := by
    rw [ha, hb, prod_smul_left, Measure.prod_smul_right, smul_smul]
  have hdg : dg = (a * b) • dg := by
    conv_lhs => rw [hν₁]
    rw [hprod, Measure.prod_smul_right, Measure.map_smul _ C.continuous_iwasawaMap.aemeasurable, ← hν₂]
  obtain ⟨S, hS, hSn⟩ := exists_compact_mem_nhds (1 : G)
  have h0 : dg S ≠ 0 := (measure_pos_of_mem_nhds dg hSn).ne'
  have htop : dg S ≠ ∞ := hS.measure_lt_top.ne
  have hab : a * b = 1 := by
    have h := congrArg (fun μ : Measure G => μ S) hdg
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at h
    have h' : ((a * b : ℝ≥0) : ℝ≥0∞) = 1 :=
      (ENNReal.mul_left_inj h0 htop).mp (by rw [one_mul]; exact h.symm)
    exact_mod_cast h'
  rw [hprod, hab, one_smul]

theorem radicalMeasure_spec (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M)
    [dm.IsHaarMeasure] :
    C.IsProductHaar (C.radicalMeasure dg dm) ∧
      C.IsIwasawaMeasure dg dm (C.radicalMeasure dg dm) := by
  have h := C.exists_productHaar dg dm
  rw [radicalMeasure, dite_eq_left h]
  exact h.choose_spec

theorem radicalMeasure_smul (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M)
    [dm.IsHaarMeasure] {a b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) :
    C.radicalMeasure (a • dg) (b • dm) = (a / b) • C.radicalMeasure dg dm := by
  have : (a • dg).IsHaarMeasure := IsHaarMeasure.nnreal_smul _ ha
  have : (b • dm).IsHaarMeasure := IsHaarMeasure.nnreal_smul _ hb
  obtain ⟨⟨du, _, dk, _, hν⟩, hI⟩ := C.radicalMeasure_spec dg dm
  have : ((a / b) • du).IsHaarMeasure := IsHaarMeasure.nnreal_smul _ (div_ne_zero ha hb)
  rw [hν] at hI ⊢
  refine C.eq_of_isIwasawaMeasure (a • dg) (b • dm) (C.radicalMeasure_spec _ _).1
    ⟨(a / b) • du, inferInstance, dk, inferInstance, by rw [prod_smul_left]⟩
    (C.radicalMeasure_spec _ _).2 ?_
  have hba : b * (a / b) = a := by rw [mul_comm, div_mul_cancel₀ a hb]
  rw [IsIwasawaMeasure, prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.map_smul _ C.continuous_iwasawaMap.aemeasurable,
    hba, ← hI]

end IwasawaChart

/-- The measure on `U × K` exists, is unique, and scales by `a / b` when the Haar measures on `G`
and `M` are multiplied by `a` and `b`. -/
theorem iwasawaMeasure : IwasawaMeasureStatement.{u, v} := by
  intro G _ _ _ _ _ _ _ _ M _ _ _ _ _ _ _ _ C dg _ dm _
  exact ⟨C.radicalMeasure_spec dg dm,
    fun ν hν hI => C.eq_of_isIwasawaMeasure dg dm hν (C.radicalMeasure_spec dg dm).1 hI
      (C.radicalMeasure_spec dg dm).2,
    fun a b ha hb => C.radicalMeasure_smul dg dm ha hb⟩

end Measure

end Langlands.TraceFormula.Local.ConstantTerm
