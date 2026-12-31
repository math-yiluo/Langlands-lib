import Langlands.Stabilization.TwistedElliptic.AdelicOnePlaceProduct
import Langlands.Stabilization.TwistedElliptic.AdelicRefinementIntegration
import Langlands.Stabilization.TwistedElliptic.ProjectionBoxAssembly

/-! # Central integration on one-place rectangles -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter Metric
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic AdelicGroupPoints CentralSequence

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [NumberField F]
  {B H : GroupScheme (Spec (CommRingCat.of F))}
  {K : CommGroupScheme (Spec (CommRingCat.of F))}
  {k : K.toGrp ⟶ B} {π : B ⟶ H} {dk : AdelicMeasure K.toGrp}
  {S A : Subgroup (AdelicGroupPoints F B)} {T D : Subgroup (AdelicGroupPoints F H)}
  {p : Place F}

local notation "j" => AdelicGroupPoints.map F K.toGrp B k
local notation "φ" => AdelicGroupPoints.map F B H π
local notation "X" => (⊤ : Subgroup (AdelicGroupPoints F K.toGrp))

/-- A one-place slice on the given supports, regarded as subsets of the
ambient adelic groups. -/
def LocalSlice (k : K.toGrp ⟶ B) (π : B ⟶ H) (U : Set (atOnly S p))
    (V : Set (atOnly T p)) (W : Set (atOnly X p)) : Prop :=
  HasSlice (AdelicGroupPoints.map F K.toGrp B k).toMonoidHom
    (AdelicGroupPoints.map F B H π).toMonoidHom
    (Subtype.val '' U) (Subtype.val '' V) (Subtype.val '' W)

private theorem atOnly_map {G G' : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ G')
    {R : Subgroup (AdelicGroupPoints F G)} (x : atOnly R p) :
    ∀ q, q ≠ p → atPlace F G' q (AdelicGroupPoints.map F G G' f x) = 1 := by
  intro q hq
  rw [atPlace_map, ((mem_atOnly _ _ _).mp x.property).2 q hq, map_one]

private theorem away_map {G G' : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ G')
    {R E : Subgroup (AdelicGroupPoints F G)} (h : away R p = E) (x : E) :
    atPlace F G' p (AdelicGroupPoints.map F G G' f x) = 1 := by
  have hx : x.val ∈ away R p := h.symm ▸ x.property
  rw [atPlace_map, show atPlace F G p x.val = 1 from hx.2, map_one]

variable {U : Set (atOnly S p)} {V : Set (atOnly T p)} {W : Set (atOnly (⊤ : Subgroup (AdelicGroupPoints F K.toGrp)) p)}
  {C : Set A} {κ : Measure (away (⊤ : Subgroup (AdelicGroupPoints F K.toGrp)) p)} {ν : Measure A} {δ : Measure D}
  {m : AdelicMeasure B} {l : AdelicMeasure H}

private def outsideWeight (k : K.toGrp ⟶ B) (π : B ⟶ H) (κ : Measure (away X p))
    (C : Set A) (a : D) : ℝ≥0∞ := by
  classical
  exact if h : a.val ∈ AdelicGroupPoints.map F B H π '' (Subtype.val '' C) then
    κ {t | AdelicGroupPoints.map F K.toGrp B k t.val * h.choose ∈ Subtype.val '' C}
  else 0

variable [IsAffine B.X.left] [IsAffine H.X.left]

omit [IsAffine B.X.left] in
private theorem image_rectangle (ha : away S p = A) (hd : away T p = D)
    (hs : LocalSlice k π U V W) (y : atOnly T p) (a : D)
    (hy : y.val * a.val ∈ φ '' (joinAt S A p '' (U ×ˢ C))) :
    y ∈ V ∧ a.val ∈ φ '' (Subtype.val '' C) := by
  obtain ⟨_, ⟨⟨x,c⟩, ⟨hx,hc⟩, rfl⟩, he⟩ := hy
  change φ (x.val * c.val) = _ at he
  rw [map_mul] at he
  have had : a.val ∈ away T p := hd.symm ▸ a.property
  obtain ⟨hl,hr⟩ := unique_at_away (atOnly_map π x) ((mem_atOnly _ _ _).mp y.property).2
    (away_map π ha c) had.2 he
  have h : φ x.val ∈ Subtype.val '' V := hs.1 ⟨x,hx,rfl⟩
  rw [hl] at h
  obtain ⟨z,hz,hzy⟩ := h
  exact ⟨Subtype.val_injective hzy ▸ hz,
    _, ⟨c,hc,rfl⟩, hr⟩

omit [IsAffine H.X.left] in
private theorem translate_rectangle (ha : away S p = A)
    (x : atOnly S p) (c : A) (t : atOnly X p) (b : away X p) :
    j (t.val * b.val) * (x.val * c.val) ∈ joinAt S A p '' (U ×ˢ C) ↔
      j t.val * x.val ∈ Subtype.val '' U ∧ j b.val * c.val ∈ Subtype.val '' C := by
  have ht := atOnly_map k t
  have hb := away_map k (R := X) rfl b
  have hx := ((mem_atOnly _ _ _).mp x.property).2
  have hc : c.val ∈ away S p := ha.symm ▸ c.property
  rw [map_mul, mul_assoc, ← mul_assoc (j b.val), ← commute_at_away hx hb,
    mul_assoc, ← mul_assoc]
  constructor
  · rintro ⟨⟨z,d⟩, ⟨hz,hd⟩, he⟩
    have hda : d.val ∈ away S p := ha.symm ▸ d.property
    obtain ⟨h₁,h₂⟩ := unique_at_away ((mem_atOnly _ _ _).mp z.property).2
      (x := z.val) (y := j t.val * x.val) (a := d.val) (b := j b.val * c.val)
      (by intro q hq; rw [map_mul, ht q hq, hx q hq, one_mul]) hda.2
      (by rw [map_mul, hb, one_mul]; exact hc.2) he
    exact ⟨⟨z,hz,h₁⟩,⟨d,hd,h₂⟩⟩
  · rintro ⟨⟨z,hz,hz'⟩,⟨d,hd,hd'⟩⟩
    exact ⟨(z,d),⟨hz,hd⟩,congrArg₂ (· * ·) hz' hd'⟩

omit [IsAffine B.X.left] [IsAffine H.X.left] in
private theorem average_zero {R : Set (AdelicGroupPoints F B)}
    {g : AdelicGroupPoints F H → ℝ≥0∞} (h : CentralSequence k π)
    (hg : Average k π dk (R.indicator 1) g) (y : AdelicGroupPoints F H) (hy : y ∉ φ '' R) :
    g y = 0 := by
  by_cases ht : y ∈ Set.range (φ)
  · obtain ⟨x,rfl⟩ := ht
    rw [hg.2]
    apply lintegral_eq_zero_of_ae_eq_zero
    refine Eventually.of_forall fun t => Set.indicator_of_notMem ?_ _
    intro ht
    exact hy ⟨_,ht, by rw [map_mul, h.map_kernel, one_mul]⟩
  · exact hg.1 y ht

omit [IsAffine H.X.left] in
private theorem average_lift (ha : away S p = A) (d : OnePlaceProduct X p dk κ)
    {g : AdelicGroupPoints F H → ℝ≥0∞}
    (hr : MeasurableSet (joinAt S A p '' (U ×ˢ C)))
    (hg : Average k π dk ((joinAt S A p '' (U ×ˢ C)).indicator 1) g)
    (x : atOnly S p) (c : A)
    (hx : ∀ t, j t * x.val ∈ Subtype.val '' U ↔ t ∈ Subtype.val '' W) :
    g (φ (x.val * c.val)) = d.slice W * κ {b | j b.val * c.val ∈ Subtype.val '' C} := by
  let R := joinAt S A p '' (U ×ˢ C)
  let f := fun t => j t * (x.val * c.val)
  have hf : Measurable f := ((j).continuous.mul continuous_const).measurable
  have he : joinAt X (away X p) p ⁻¹' (f ⁻¹' R) =
      W ×ˢ {b : away X p | j b.val * c.val ∈ Subtype.val '' C} := by
    ext ⟨t,b⟩
    change j (t.val * b.val) * (x.val * c.val) ∈ joinAt S A p '' (U ×ˢ C) ↔ _
    rw [translate_rectangle ha, hx]
    exact and_congr_left' (Subtype.val_injective.mem_set_image)
  have := d.awayFinite
  rw [hg.2]
  change (∫⁻ t, (f ⁻¹' R).indicator 1 t ∂dk) = _
  rw [lintegral_indicator_one (hr.preimage hf)]
  conv_lhs => rw [d.eq]
  rw [d.embed.map_apply, he, Measure.prod_prod]

private theorem average_inside (h : CentralSequence k π) (ha : away S p = A) (hd : away T p = D)
    (d : OnePlaceProduct X p dk κ) {g : AdelicGroupPoints F H → ℝ≥0∞}
    (hr : MeasurableSet (joinAt S A p '' (U ×ˢ C)))
    (hg : Average k π dk ((joinAt S A p '' (U ×ˢ C)).indicator 1) g)
    (hs : LocalSlice k π U V W) (hw : 1 ∈ W) (y : atOnly T p) (hy : y ∈ V) (a : D) :
    g (y.val * a.val) = d.slice W * outsideWeight k π κ C a := by
  unfold outsideWeight
  split_ifs with h₀
  · obtain ⟨x,hx,hx'⟩ := hs.2 y.val ⟨y,hy,rfl⟩
    change φ x = y.val at hx
    change ∀ t, j t * x ∈ Subtype.val '' U ↔ t ∈ Subtype.val '' W at hx'
    have hu : x ∈ Subtype.val '' U := by
      simpa only [map_one, one_mul] using (hx' 1).mpr ⟨1,hw,rfl⟩
    obtain ⟨u,_,rfl⟩ := hu
    obtain ⟨c,_,he⟩ := h₀.choose_spec.1
    have hc : φ c.val = a.val := (congrArg (φ) he).trans h₀.choose_spec.2
    rw [← he, ← hx, ← hc, ← map_mul]
    exact average_lift ha d hr hg u c hx'
  · rw [mul_zero]
    exact average_zero h hg _ fun he => h₀ (image_rectangle ha hd hs y a he).2

/-- This factor depends on the two outside groups, the outside measures,
the compact thickening, and the torus slice. It is independent of the two
local stabilizer groups. -/
def fibreFactor (k : K.toGrp ⟶ B) (π : B ⟶ H) (d : OnePlaceProduct X p dk κ)
    (δ : Measure D) (C : Set A) (W : Set (atOnly X p)) : ℝ≥0∞ :=
  ∫⁻ a, d.slice W * outsideWeight k π κ C a ∂δ

/-- Integrating a rectangle with a prescribed local slice yields a common
factor times the measure of the projected local set. -/
theorem LocalSlice.integral (hs : LocalSlice k π U V W) (hw : 1 ∈ W)
    (h : CentralSequence k π) (hK : IsTorus K.toGrp)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) (hdk : dk.IsHaarMeasure)
    (s : OnePlaceProduct S p m ν) (t : OnePlaceProduct T p l δ) (d : OnePlaceProduct X p dk κ)
    (b : ℝ≥0) (hi : Integrates k π dk (b • m) l) (hu : MeasurableSet U)
    (hv : MeasurableSet V) (hc : MeasurableSet C) :
    (b : ℝ≥0∞) * (s.slice U * ν C) = fibreFactor k π d δ C W * t.slice V := by
  let R := joinAt S A p '' (U ×ˢ C)
  have hr : MeasurableSet R := s.embed.measurableSet_image.mpr (hu.prod hc)
  have hf : Measurable (R.indicator (1 : AdelicGroupPoints F B → ℝ≥0∞)) :=
    measurable_const.indicator hr
  obtain ⟨g,hg,ha⟩ := h.exists_average hK hB hH hdk _ hf
  have he := hi _ _ hf hg ha
  have := s.awayFinite
  have hm : m R = s.slice U * ν C := by
    conv_lhs => rw [s.eq]
    rw [s.embed.map_apply, Set.preimage_image_eq _ s.embed.injective, Measure.prod_prod]
  rw [lintegral_indicator_one hr, Measure.smul_apply, hm, t.lintegral hg] at he
  refine he.symm.trans ?_
  rw [← lintegral_indicator_const hv]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ V
  · rw [Set.indicator_of_mem hy]
    exact lintegral_congr (average_inside h s.outside t.outside d hr ha hs hw y hy)
  · rw [Set.indicator_of_notMem hy]
    apply lintegral_eq_zero_of_ae_eq_zero
    exact Eventually.of_forall fun a => average_zero h ha _ fun h' =>
      hy (image_rectangle s.outside t.outside hs y a h').1

end Langlands.Stabilization.TwistedElliptic.TraceDensity
