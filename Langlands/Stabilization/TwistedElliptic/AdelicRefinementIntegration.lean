import Langlands.Stabilization.TwistedElliptic.EnlargementIndependenceReductionProof
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Proportionality for integration over central fibres on adelic subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj ENNReal NNReal Pointwise

namespace Langlands.Stabilization.TwistedElliptic.CentralSequence

open GroupScheme Global Adelic

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [NumberField F]
  {B H : GroupScheme (Spec (CommRingCat.of F))}
  {K : CommGroupScheme (Spec (CommRingCat.of F))}
  {k : K.toGrp ⟶ B} {π : B ⟶ H} {dk : AdelicMeasure K.toGrp}

local notation "j" => AdelicGroupPoints.map F K.toGrp B k
local notation "φ" => AdelicGroupPoints.map F B H π

section Fibre

variable [IsAffine B.X.left] [IsAffine H.X.left] [IsAffine K.toGrp.X.left]

private def fibre (k : K.toGrp ⟶ B) (π : B ⟶ H) (dk : AdelicMeasure K.toGrp)
    (y : AdelicGroupPoints F H) : AdelicMeasure B := by
  classical
  exact if h : y ∈ Set.range (AdelicGroupPoints.map F B H π) then
    dk.map (fun t => AdelicGroupPoints.map F K.toGrp B k t * h.choose) else 0

omit [IsAffine H.X.left] [IsAffine K.toGrp.X.left] in
private theorem measurable_shift (b : AdelicGroupPoints F B) :
    Measurable (fun t => j t * b) := ((j).continuous.mul continuous_const).measurable

omit [IsAffine H.X.left] [IsAffine K.toGrp.X.left] in
private theorem fibre_lintegral {f : AdelicGroupPoints F B → ℝ≥0∞}
    {g : AdelicGroupPoints F H → ℝ≥0∞} (hf : Measurable f) (ha : Average k π dk f g)
    (y : AdelicGroupPoints F H) : (∫⁻ x, f x ∂fibre k π dk y) = g y := by
  unfold fibre
  split_ifs with h
  · rw [lintegral_map hf (measurable_shift (k := k) h.choose)]
    exact (ha.2 h.choose).symm.trans (congrArg g h.choose_spec)
  · rw [ha.1 _ h, lintegral_zero_measure]

omit [IsAffine H.X.left] [IsAffine K.toGrp.X.left] in
private theorem fibre_measurable (h : CentralSequence k π) (hK : IsTorus K.toGrp)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) (hdk : dk.IsHaarMeasure) :
    Measurable (fibre k π dk) := by
  refine Measure.measurable_of_measurable_coe _ fun C hC => ?_
  have hf : Measurable (C.indicator (1 : AdelicGroupPoints F B → ℝ≥0∞)) :=
    measurable_const.indicator hC
  obtain ⟨g,hg,ha⟩ := h.exists_average hK hB hH hdk _ hf
  have he (y) : fibre k π dk y C = g y := by
    rw [← lintegral_indicator_one hC]
    exact fibre_lintegral hf ha y
  exact (funext he).symm ▸ hg

omit [IsAffine H.X.left] [IsAffine K.toGrp.X.left] in
private theorem fibre_apply (h : CentralSequence k π) (hK : IsTorus K.toGrp)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) (hdk : dk.IsHaarMeasure)
    {C : Set (AdelicGroupPoints F B)} (hC : MeasurableSet C) (b : AdelicGroupPoints F B) :
    fibre k π dk (φ b) C = dk ((fun t => j t * b) ⁻¹' C) := by
  have hf : Measurable (C.indicator (1 : AdelicGroupPoints F B → ℝ≥0∞)) :=
    measurable_const.indicator hC
  obtain ⟨g,_,ha⟩ := h.exists_average hK hB hH hdk _ hf
  rw [← lintegral_indicator_one hC, fibre_lintegral hf ha, ha.2,
    ← lintegral_indicator_one (hC.preimage (measurable_shift (k := k) b))]
  rfl

omit [IsAffine H.X.left] [IsAffine K.toGrp.X.left] in
private theorem fibre_zero (h : CentralSequence k π) {C : Set (AdelicGroupPoints F B)}
    (hC : MeasurableSet C) {y : AdelicGroupPoints F H} (hy : y ∉ φ '' C) :
    fibre k π dk y C = 0 := by
  unfold fibre
  split_ifs with hy'
  · rw [Measure.map_apply (measurable_shift (k := k) hy'.choose) hC]
    have he : (fun t => j t * hy'.choose) ⁻¹' C = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro t ht
      apply hy
      exact ⟨_,ht, by rw [map_mul, h.map_kernel, one_mul, hy'.choose_spec]⟩
    rw [he, measure_empty]
  · rfl

variable {S : Subgroup (AdelicGroupPoints F B)} {T : Subgroup (AdelicGroupPoints F H)}
  {ν : Measure T}

omit [IsAffine H.X.left] [IsAffine K.toGrp.X.left] in
private theorem supported (h : CentralSequence k π) (hS : IsClosed (S : Set (AdelicGroupPoints F B)))
    (hs : S = T.comap (φ).toMonoidHom) (hm : Measurable (fibre k π dk)) :
    (Measure.comap (Subtype.val : S → _) (ν.bind (fibre k π dk ∘ Subtype.val))).map Subtype.val =
      ν.bind (fibre k π dk ∘ Subtype.val) := by
  refine (map_comap_subtype_coe hS.measurableSet (ν.bind (fibre k π dk ∘ Subtype.val))).trans ?_
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change (ν.bind (fibre k π dk ∘ Subtype.val)) (S : Set (AdelicGroupPoints F B))ᶜ = 0
  rw [Measure.bind_apply hS.measurableSet.compl (hm.comp measurable_subtype_coe).aemeasurable]
  apply lintegral_eq_zero_of_ae_eq_zero
  refine Eventually.of_forall fun y => h.fibre_zero hS.measurableSet.compl ?_
  rintro ⟨x,hx,he⟩
  apply hx
  rw [hs]
  change φ x ∈ T
  rw [he]
  exact y.property

omit [IsAffine H.X.left] [IsAffine K.toGrp.X.left] in
private theorem integrates_bind (hm : Measurable (fibre k π dk)) :
    Integrates k π dk (ν.bind (fibre k π dk ∘ Subtype.val)) (ν.map Subtype.val) := by
  intro f g hf hg ha
  rw [lintegral_map hg measurable_subtype_coe,
    Measure.lintegral_bind (hm.comp measurable_subtype_coe).aemeasurable hf.aemeasurable]
  exact lintegral_congr fun y => (fibre_lintegral hf ha y.val).symm

private theorem finite_bind (h : CentralSequence k π) (hK : IsTorus K.toGrp)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) (hdk : dk.IsHaarMeasure)
    (hT : IsClosed (T : Set (AdelicGroupPoints F H))) [ν.IsHaarMeasure] (hm : Measurable (fibre k π dk)) :
    IsFiniteMeasureOnCompacts (ν.bind (fibre k π dk ∘ Subtype.val)) := by
  have : IsClosedImmersion k.hom.hom.left := h.1
  have hj := AdelicGroupPoints.isClosedEmbedding_map F K.toGrp B k
  constructor
  intro C hC
  let D := (Subtype.val : T → _) ⁻¹' (φ '' C)
  let E := j ⁻¹' (C * C⁻¹)
  have hD : IsCompact D := hT.isClosedEmbedding_subtypeVal.isCompact_preimage
    (hC.image (φ).continuous)
  have hE : IsCompact E := hj.isCompact_preimage (hC.mul hC.inv)
  rw [Measure.bind_apply hC.measurableSet (hm.comp measurable_subtype_coe).aemeasurable]
  refine lt_of_le_of_lt (b := ∫⁻ y, D.indicator (fun _ => dk E) y ∂ν) (lintegral_mono ?_) ?_
  · intro y
    simp only [Function.comp_apply]
    by_cases hy : y ∈ D
    · rw [Set.indicator_of_mem hy]
      obtain ⟨b,hb,he⟩ := hy
      rw [← he, h.fibre_apply hK hB hH hdk hC.measurableSet]
      apply measure_mono
      intro t ht
      exact Set.mem_mul.mpr ⟨j t * b,ht,b⁻¹,Set.inv_mem_inv.mpr hb,mul_inv_cancel_right _ _⟩
    · rw [Set.indicator_of_notMem hy, h.fibre_zero hC.measurableSet hy]
  · rw [lintegral_indicator_const hD.measurableSet]
    exact ENNReal.mul_lt_top hE.measure_lt_top hD.measure_lt_top

omit [IsAffine K.toGrp.X.left] in
private theorem invariant_of_integrates (h : CentralSequence k π) (hK : IsTorus K.toGrp)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) (hdk : dk.IsHaarMeasure)
    [ν.IsHaarMeasure] (hS : IsClosed (S : Set (AdelicGroupPoints F B))) (hs : S = T.comap (φ).toMonoidHom)
    (mS : Measure S) (hi : Integrates k π dk (mS.map Subtype.val) (ν.map Subtype.val)) :
    mS.IsMulLeftInvariant := by
  have he := MeasurableEmbedding.subtype_coe hS.measurableSet
  constructor
  intro a
  let b : T := ⟨φ a, by exact hs ▸ a.property⟩
  apply he.map_injective
  apply (Measure.ext_iff_lintegral _).mpr
  intro f hf
  obtain ⟨g,hg,ha⟩ := h.exists_average hK hB hH hdk f hf
  have ha' : Average k π dk (fun x => f (a.val * x)) (fun y => g (b.val * y)) := by
    constructor
    · intro y hy
      apply ha.1
      rintro ⟨x,hx⟩
      apply hy
      exact ⟨a.val⁻¹ * x, by rw [map_mul, map_inv, hx]; exact inv_mul_cancel_left b.val y⟩
    · intro x
      change g (φ a.val * φ x) = _
      rw [← map_mul, ha.2]
      apply lintegral_congr
      intro t
      rw [← mul_assoc, (h.commute t a.val).eq, mul_assoc]
  have hfa : Measurable (fun x => f (a.val * x)) :=
    hf.comp (continuous_const.mul continuous_id).measurable
  have hgb : Measurable (fun y => g (b.val * y)) :=
    hg.comp (continuous_const.mul continuous_id).measurable
  have hh := hi _ _ hfa hgb ha'
  have hi' := hi f g hf hg ha
  rw [lintegral_map hgb measurable_subtype_coe, lintegral_map hfa measurable_subtype_coe] at hh
  rw [lintegral_map hg measurable_subtype_coe, lintegral_map hf measurable_subtype_coe] at hi'
  refine (lintegral_map hf (measurable_subtype_coe (p := fun x => x ∈ S))).trans ?_
  have hmul : Measurable (fun x : S => a * x) := (continuous_const.mul continuous_id).measurable
  have hfs : Measurable (fun x : S => f x.val) := hf.comp measurable_subtype_coe
  refine (lintegral_map hfs hmul).trans (hh.symm.trans ?_)
  exact (lintegral_mul_left_eq_self (fun y : T => g y.val) b).trans
    (hi'.trans (lintegral_map hf measurable_subtype_coe).symm)

/-- Haar integration on the inverse image of a closed subgroup agrees up to
scale with integration on that subgroup after averaging along the kernel. -/
theorem exists_smul_integrates (h : CentralSequence k π) (hK : IsTorus K.toGrp)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) (hdk : dk.IsHaarMeasure)
    (hS : IsClosed (S : Set (AdelicGroupPoints F B)))
    (hT : IsClosed (T : Set (AdelicGroupPoints F H))) (hs : S = T.comap (φ).toMonoidHom)
    (m : Measure S) (ν : Measure T) [m.IsHaarMeasure] [ν.IsHaarMeasure] :
    ∃ c : ℝ≥0, Integrates k π dk ((c • m).map Subtype.val) (ν.map Subtype.val) := by
  have := hB.isAffineHom
  have := hB.smooth
  have : SecondCountableTopology (AdelicGroupPoints F B) :=
    AdelicGroupPoints.secondCountableTopology F B
  have : LocallyCompactSpace S := hS.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology S :=
    hS.isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  let m₀ := ν.bind (fibre k π dk ∘ Subtype.val)
  let m' := m₀.comap (Subtype.val : S → _)
  have hm := h.fibre_measurable hK hB hH hdk
  have hp : m'.map Subtype.val = m₀ := h.supported hS hs hm
  have hi : Integrates k π dk (m'.map Subtype.val) (ν.map Subtype.val) := by
    rw [hp]
    exact integrates_bind hm
  have : IsFiniteMeasureOnCompacts m₀ := h.finite_bind hK hB hH hdk hT hm
  have : IsFiniteMeasureOnCompacts m' := by
    constructor
    intro C hC
    have hc := hC.image (continuous_subtype_val (p := fun x => x ∈ S))
    have ht : m₀ (Subtype.val '' C) < ∞ := hc.measure_lt_top
    rw [← hp, Measure.map_apply (show Measurable (Subtype.val : S → _) from measurable_subtype_coe) hc.measurableSet,
      Set.preimage_image_eq _ Subtype.val_injective] at ht
    exact ht
  have : m'.IsMulLeftInvariant := h.invariant_of_integrates hK hB hH hdk hS hs m' hi
  rw [Measure.isMulLeftInvariant_eq_smul m' m] at hi
  exact ⟨_, hi⟩

end Fibre

end Langlands.Stabilization.TwistedElliptic.CentralSequence
