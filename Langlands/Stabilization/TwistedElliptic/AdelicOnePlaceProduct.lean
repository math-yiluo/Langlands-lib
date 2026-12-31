import Langlands.Stabilization.TwistedElliptic.TraceDensityHaar
import Langlands.Stabilization.TwistedElliptic.TraceDensityCalibration

/-! # Haar factorization with a prescribed measure away from one place -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter Metric
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {F : Type u} [Field F] [NumberField F]
  {H : GroupScheme (Spec (CommRingCat.of F))}
  {S T A : Subgroup (AdelicGroupPoints F H)} {p : Place F}
  {L : ∀ q : Place F, Subgroup (PlaceGroupPoints F H q)}

theorem isClosed_away [IsAffine H.X.left]
    (hS : IsClosed (S : Set (AdelicGroupPoints F H))) (p : Place F) :
    IsClosed (away S p : Set (AdelicGroupPoints F H)) :=
  hS.inter (isClosed_singleton.preimage (atPlace F H p).continuous)

/-- Inserting the two factors in the adelic group. -/
def joinAt (S A : Subgroup (AdelicGroupPoints F H)) (p : Place F)
    (x : atOnly S p × A) : AdelicGroupPoints F H := x.1.val * x.2.val

section Split

variable [IsAffine H.X.left]

theorem unique_at_away {x y a b : AdelicGroupPoints F H}
    (hx : ∀ q, q ≠ p → atPlace F H q x = 1)
    (hy : ∀ q, q ≠ p → atPlace F H q y = 1)
    (ha : atPlace F H p a = 1) (hb : atPlace F H p b = 1)
    (he : x * a = y * b) : x = y ∧ a = b := by
  have h : x = y := by
    apply ext_atPlace F H
    intro q
    by_cases hq : q = p
    · subst q
      simpa only [map_mul, ha, hb, mul_one] using congrArg (atPlace F H p) he
    · rw [hx q hq, hy q hq]
  exact ⟨h, mul_left_cancel (h ▸ he : y * a = y * b)⟩

theorem commute_at_away {x a : AdelicGroupPoints F H}
    (hx : ∀ q, q ≠ p → atPlace F H q x = 1) (ha : atPlace F H p a = 1) :
    x * a = a * x := by
  apply ext_atPlace F H
  intro q
  rw [map_mul, map_mul]
  by_cases hq : q = p
  · subst q
    rw [ha, one_mul, mul_one]
  · rw [hx q hq, one_mul, mul_one]

private def localPart (h : IsPlacewise S L) (p : Place F) (g : S) : atOnly S p :=
  h.atOnlyEquiv p ⟨atPlace F H p g, (h g).mp g.property p⟩

private theorem localPart_at (h : IsPlacewise S L) (p : Place F) (g : S) :
    atPlace F H p (localPart h p g) = atPlace F H p g := atPlace_ofPlace_same _ _ _ _

private theorem continuous_localPart (h : IsPlacewise S L) (p : Place F) :
    Continuous (localPart h p) :=
  (h.atOnlyEquiv p).continuous.comp
    (((atPlace F H p).continuous.comp continuous_subtype_val).subtype_mk _)

private def awayPart (h : IsPlacewise S L) (p : Place F) (g : S) : away S p :=
  ⟨(localPart h p g).val⁻¹ * g.val,
   S.mul_mem (S.inv_mem (localPart h p g).property.1) g.property, by
    change atPlace F H p ((localPart h p g).val⁻¹ * g.val) = 1
    rw [map_mul, map_inv, localPart_at, inv_mul_cancel]⟩

private theorem continuous_awayPart (h : IsPlacewise S L) (p : Place F) :
    Continuous (awayPart h p) :=
  (((continuous_subtype_val.comp (continuous_localPart h p)).inv).mul
    continuous_subtype_val).subtype_mk _

private def joinSub (S : Subgroup (AdelicGroupPoints F H)) (p : Place F)
    (x : atOnly S p × away S p) : S :=
  ⟨joinAt S _ p x, S.mul_mem x.1.property.1 x.2.property.1⟩

private theorem join_parts (h : IsPlacewise S L) (p : Place F) (g : S) :
    joinSub S p (localPart h p g, awayPart h p g) = g :=
  Subtype.ext (mul_inv_cancel_left (localPart h p g).val g.val)

private theorem injective_joinSub (S : Subgroup (AdelicGroupPoints F H)) (p : Place F) :
    Function.Injective (joinSub S p) := by
  intro x y he
  obtain ⟨h₁,h₂⟩ := unique_at_away ((mem_atOnly _ _ _).mp x.1.property).2
    ((mem_atOnly _ _ _).mp y.1.property).2 x.2.property.2 y.2.property.2 (congrArg Subtype.val he)
  exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)

private def splitAt (h : IsPlacewise S L) (p : Place F) :
    (atOnly S p × away S p) ≃ₜ* S where
  toFun := joinSub S p
  invFun g := (localPart h p g, awayPart h p g)
  left_inv x := injective_joinSub S p (join_parts h p _)
  right_inv := join_parts h p
  map_mul' x y := by
    apply Subtype.ext
    change (x.1.val * y.1.val) * (x.2.val * y.2.val) =
      x.1.val * x.2.val * (y.1.val * y.2.val)
    rw [mul_assoc, ← mul_assoc y.1.val,
      commute_at_away ((mem_atOnly _ _ _).mp y.1.property).2 x.2.property.2, mul_assoc, mul_assoc]
  continuous_toFun := by unfold joinSub joinAt; fun_prop
  continuous_invFun := (continuous_localPart h p).prodMk (continuous_awayPart h p)

end Split

/-- Factorization of an ambient measure into a one-place Haar measure
and a fixed measure away from that place. -/
structure OnePlaceProduct (S : Subgroup (AdelicGroupPoints F H)) (p : Place F)
    (m : AdelicMeasure H) (ν : Measure A) where
  closed : IsClosed (S : Set (AdelicGroupPoints F H))
  outside : away S p = A
  slice : Measure (atOnly S p)
  haar : slice.IsHaarMeasure
  finite : SFinite slice
  awayFinite : SFinite ν
  embed : MeasurableEmbedding (joinAt S A p)
  eq : m = (slice.prod ν).map (joinAt S A p)

variable [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

theorem IsPlacewise.onePlaceProduct (h : IsPlacewise S L)
    (hS : IsClosed (S : Set (AdelicGroupPoints F H))) (ha : away S p = A)
    (m : Measure S) [m.IsHaarMeasure] (ν : Measure A) [ν.IsHaarMeasure] :
    Nonempty (OnePlaceProduct S p (m.map Subtype.val) ν) := by
  subst A
  have := AdelicGroupPoints.secondCountableTopology F H
  have : SecondCountableTopology (atOnly S p) :=
    (isClosed_atOnly hS p).isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have : SecondCountableTopology (away S p) :=
    (isClosed_away hS p).isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have : LocallyCompactSpace (atOnly S p) := (isClosed_atOnly hS p).locallyCompactSpace
  have : LocallyCompactSpace (away S p) := (isClosed_away hS p).locallyCompactSpace
  let e := splitAt h p
  let l : Measure (atOnly S p) := Measure.haar
  let P := l.prod ν
  let b := Measure.haarScalarFactor (m.map e.symm) P
  have hb : 0 < b := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have heq : m.map e.symm = b • P := Measure.isMulLeftInvariant_eq_smul _ _
  have he : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hi : MeasurableEmbedding (Subtype.val : S → AdelicGroupPoints F H) :=
    MeasurableEmbedding.subtype_coe hS.measurableSet
  have hb' := Measure.IsHaarMeasure.nnreal_smul l hb.ne'
  refine ⟨hS, rfl, b • l, hb', inferInstance, inferInstance, hi.comp he, ?_⟩
  rw [Measure.prod_smul_left, ← heq]
  change m.map Subtype.val = (m.map e.symm).map (Subtype.val ∘ e)
  rw [← Measure.map_map hi.measurable he.measurable, Measure.map_map he.measurable
    (show Measurable e.symm from e.symm.toHomeomorph.measurable), Function.comp_def]
  simp

private def topEquiv (H : GroupScheme (Spec (CommRingCat.of F))) :
    AdelicGroupPoints F H ≃ₜ* (⊤ : Subgroup (AdelicGroupPoints F H)) where
  toFun x := ⟨x, trivial⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val

theorem onePlaceProduct_top (m : AdelicMeasure H) [m.IsHaarMeasure] (p : Place F) :
    ∃ ν : Measure (away (⊤ : Subgroup (AdelicGroupPoints F H)) p),
      Nonempty (OnePlaceProduct ⊤ p m ν) := by
  have h : IsPlacewise (⊤ : Subgroup (AdelicGroupPoints F H)) (fun _ => ⊤) :=
    fun _ => by simp
  have hs : IsClosed ((⊤ : Subgroup (AdelicGroupPoints F H)) : Set (AdelicGroupPoints F H)) := isClosed_univ
  have := (isClosed_away hs p).locallyCompactSpace
  let e := topEquiv H
  have hi := h.onePlaceProduct hs (p := p) rfl (m.map e) Measure.haar
  have he : Measurable e := e.toHomeomorph.measurable
  rw [Measure.map_map measurable_subtype_coe he,
    show (Subtype.val ∘ e) = id from rfl, Measure.map_id] at hi
  exact ⟨_,hi⟩

namespace OnePlaceProduct

variable {m m' : AdelicMeasure H} {ν : Measure A} {K : Type*} [NontriviallyNormedField K]
  {n d b : ℕ} {M : AdelicGroupPoints F H → Matrix (Fin n) (Fin n) K}

omit [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] in
theorem lintegral (s : OnePlaceProduct S p m ν) {f : AdelicGroupPoints F H → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ x, f x ∂m) = ∫⁻ y, ∫⁻ a, f (y.val * a.val) ∂ν ∂s.slice := by
  have := s.awayFinite
  conv_lhs => rw [s.eq]
  rw [lintegral_map hf s.embed.measurable]
  exact lintegral_prod _ (hf.comp s.embed.measurable).aemeasurable

omit [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] in
theorem tube_image (c : Chart (atOnly S p) M d) (C : Set A) (r : ℝ) :
    c.tube (Subtype.val '' C) r =
      joinAt S A p '' ((c.param '' ball 0 r) ×ˢ C) := by
  ext x
  constructor
  · rintro ⟨u, hu, _, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨(c.param u, a), ⟨⟨u, hu, rfl⟩, ha⟩, rfl⟩
  · rintro ⟨⟨y,a⟩, ⟨⟨u, hu, rfl⟩, ha⟩, rfl⟩
    exact ⟨u, hu, _, ⟨a, ha, rfl⟩, rfl⟩

omit [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] in
theorem tube (s : OnePlaceProduct S p m ν) (c : Chart (atOnly S p) M d) (C : Set A) (r : ℝ) :
    m (c.tube (Subtype.val '' C) r) = s.slice (c.param '' ball 0 r) * ν C := by
  have := s.awayFinite
  conv_lhs => rw [tube_image, s.eq]
  rw [s.embed.map_apply, Set.preimage_image_eq _ s.embed.injective,
    Measure.prod_prod]

/-- Dividing out the common outside mass turns a tube comparison into
calibration for every pair of nondegenerate charts. -/
theorem calibrated [CompleteSpace K] [ν.IsHaarMeasure]
    (s : OnePlaceProduct S p m ν) (t : OnePlaceProduct T p m' ν)
    (hf : ChartField K b) (hM : M 1 = 1) (hm : ∀ x y, M (x * y) = M x * M y)
    {C : Set A} (hc : IsCompact C) (hn : C ∈ 𝓝 1)
    (ha : Agrees M b (atOnly S p) (atOnly T p) (Subtype.val '' C) m m')
    (a : Chart (atOnly S p) M d) (c : Chart (atOnly T p) M d)
    (hh : a.gram.det ≠ 0) (hg : c.gram.det ≠ 0) :
    c.Calibrated a b t.slice s.slice := by
  have := AdelicGroupPoints.secondCountableTopology F H
  have : SecondCountableTopology (atOnly S p) :=
    (isClosed_atOnly s.closed p).isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have : SecondCountableTopology (atOnly T p) :=
    (isClosed_atOnly t.closed p).isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have := s.haar
  have := t.haar
  have := s.finite
  have := t.finite
  obtain ⟨e,u,v,hu,hv,he⟩ := ha
  have hcal : v.Calibrated u b t.slice s.slice := by
    apply he.congr'
    filter_upwards with r
    rw [s.tube, t.tube, ENNReal.toReal_mul, ENNReal.toReal_mul,
      mul_div_mul_right _ _ (mass_pos_of_compact_nhds ν hc hn).ne']
  exact hcal.change hf hM hm hM hm hg hh hv hu

end OnePlaceProduct

end Langlands.Stabilization.TwistedElliptic.TraceDensity
