import Langlands.Stabilization.TwistedElliptic.AdelicTubeIntegration

/-! # Cancellation of one-place projection factors -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter Metric
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global Adelic CentralSequence

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

private theorem cancel_factor {x x' y y' c f : ℝ≥0∞} {b : ℝ≥0}
    (hc : 0 < c.toReal) (hx : x.toReal ≠ 0) (hy : y.toReal ≠ 0)
    (h : (1 : ℝ≥0∞) * (x * c) = f * y) (h' : (b : ℝ≥0∞) * (x' * c) = f * y') :
    (b : ℝ) * (x'.toReal / x.toReal) = y'.toReal / y.toReal := by
  have e := congrArg ENNReal.toReal h
  have e' := congrArg ENNReal.toReal h'
  simp only [one_mul, ENNReal.toReal_mul, ENNReal.coe_toReal] at e e'
  rw [← mul_div_assoc, div_eq_div_iff hx hy]
  apply mul_right_cancel₀ hc.ne'
  calc
    _ = (b : ℝ) * (x'.toReal * c.toReal) * y.toReal := by ring
    _ = y'.toReal * (x.toReal * c.toReal) := by rw [e',e]; ring
    _ = _ := (mul_assoc _ _ _).symm

private theorem scale_eq_one {x x' y y' : ℝ → ℝ≥0∞} {c : ℝ≥0∞} {b : ℝ≥0} {d : ℝ}
    (hc : 0 < c.toReal) (hd : 0 < d)
    (hx : Tendsto (fun r => (x' r).toReal / (x r).toReal) (𝓝[>] 0) (𝓝 d))
    (hy : Tendsto (fun r => (y' r).toReal / (y r).toReal) (𝓝[>] 0) (𝓝 d))
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ f : ℝ≥0∞,
      (1 : ℝ≥0∞) * (x r * c) = f * y r ∧ (b : ℝ≥0∞) * (x' r * c) = f * y' r) : b = 1 := by
  have he : (b : ℝ) * d = d := by
    refine tendsto_nhds_unique ((hx.const_mul (b : ℝ)).congr' ?_) hy
    filter_upwards [h, hx.eventually_ne hd.ne', hy.eventually_ne hd.ne'] with r hr hu hv
    obtain ⟨f,h₁,h₂⟩ := hr
    exact cancel_factor hc (fun h₀ => hu (by rw [h₀, div_zero]))
      (fun h₀ => hv (by rw [h₀, div_zero])) h₁ h₂
  exact NNReal.eq (mul_right_cancel₀ hd.ne' (he.trans (one_mul d).symm))

variable {F : Type u} [Field F] [NumberField F]
  {B H : GroupScheme (Spec (CommRingCat.of F))}
  {K : CommGroupScheme (Spec (CommRingCat.of F))}
  {k : K.toGrp ⟶ B} {π : B ⟶ H} {dk : AdelicMeasure K.toGrp}
  {S S' A : Subgroup (AdelicGroupPoints F B)} {T T' D : Subgroup (AdelicGroupPoints F H)}
  {p : Place F} {L : Type*} [NontriviallyNormedField L] {n m q : ℕ}
  {M : AdelicGroupPoints F B → Matrix (Fin n) (Fin n) L}
  {N : AdelicGroupPoints F H → Matrix (Fin m) (Fin m) L}

/-- Two pairs of charts with a common kernel slice on small balls and
matching ratios of trace densities. -/
def CompatibleSlices (k : K.toGrp ⟶ B) (π : B ⟶ H)
    (S S' : Subgroup (AdelicGroupPoints F B)) (T T' : Subgroup (AdelicGroupPoints F H))
    (p : Place F) (M : AdelicGroupPoints F B → Matrix (Fin n) (Fin n) L)
    (N : AdelicGroupPoints F H → Matrix (Fin m) (Fin m) L) (q : ℕ) : Prop :=
  ∃ (d e : ℕ) (u : Chart (atOnly S p) M d) (u' : Chart (atOnly S' p) M d)
      (v : Chart (atOnly T p) N e) (v' : Chart (atOnly T' p) N e),
    u.gram.det ≠ 0 ∧ u'.gram.det ≠ 0 ∧ v.gram.det ≠ 0 ∧ v'.gram.det ≠ 0 ∧
    u'.density q * v.density q = v'.density q * u.density q ∧
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ W, 1 ∈ W ∧
      LocalSlice k π (u.param '' ball 0 r) (v.param '' ball 0 r) W ∧
      LocalSlice k π (u'.param '' ball 0 r) (v'.param '' ball 0 r) W

variable [IsAffine B.X.left] [IsAffine H.X.left] [LocallyOfFiniteType B.X.hom]
  [LocallyOfFiniteType H.X.hom] [CompleteSpace L]

private theorem CompatibleSlices.scale (hs : CompatibleSlices k π S S' T T' p M N q)
    (h : CentralSequence k π) (hK : IsTorus K.toGrp)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) (hdk : dk.IsHaarMeasure)
    {a a' : AdelicMeasure B} {b b' : AdelicMeasure H}
    {ν : Measure A} {δ : Measure D} [ν.IsHaarMeasure] [δ.IsHaarMeasure]
    (s : OnePlaceProduct S p a ν) (s' : OnePlaceProduct S' p a' ν)
    (t : OnePlaceProduct T p b δ) (t' : OnePlaceProduct T' p b' δ)
    {κ : Measure (away (⊤ : Subgroup (AdelicGroupPoints F K.toGrp)) p)}
    (z : OnePlaceProduct ⊤ p dk κ)
    (hf : ChartField L q) (hM : M 1 = 1) (hm : ∀ x y, M (x * y) = M x * M y)
    (hN : N 1 = 1) (hn : ∀ x y, N (x * y) = N x * N y)
    {C : Set A} (hc : IsCompact C) (hc' : C ∈ 𝓝 1)
    {E : Set D} (he : IsCompact E) (he' : E ∈ 𝓝 1)
    (hu : Agrees M q (atOnly S p) (atOnly S' p) (Subtype.val '' C) a a')
    (hv : Agrees N q (atOnly T p) (atOnly T' p) (Subtype.val '' E) b b')
    (i : Integrates k π dk a b) (c : ℝ≥0) (i' : Integrates k π dk (c • a') b') : c = 1 := by
  obtain ⟨d,e,u,u',v,v',hu₁,hu₂,hv₁,hv₂,hd,hw⟩ := hs
  have h₁ := s.calibrated s' hf hM hm hc hc' hu u u' hu₁ hu₂
  have h₂ := t.calibrated t' hf hN hn he he' hv v v' hv₁ hv₂
  unfold Chart.Calibrated at h₁ h₂
  have heq := (div_eq_div_iff (u.density_pos q hu₁).ne' (v.density_pos q hv₁).ne').mpr hd
  rw [← heq] at h₂
  apply scale_eq_one (b := c) (mass_pos_of_compact_nhds ν hc hc')
    (div_pos (u'.density_pos q hu₂) (u.density_pos q hu₁)) h₁ h₂
  filter_upwards [hw, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds u.positive),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds u'.positive),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds v.positive),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds v'.positive)] with r hr ru ru' rv rv'
  obtain ⟨W,hw,hx,hy⟩ := hr
  exact ⟨fibreFactor k π z δ C W,
    hx.integral hw h hK hB hH hdk s t z 1 (by rw [one_smul]; exact i)
      (u.isOpen_image_ball (le_of_lt ru)).measurableSet
      (v.isOpen_image_ball (le_of_lt rv)).measurableSet hc.measurableSet,
    hy.integral hw h hK hB hH hdk s' t' z c i'
      (u'.isOpen_image_ball (le_of_lt ru')).measurableSet
      (v'.isOpen_image_ball (le_of_lt rv')).measurableSet hc.measurableSet⟩

/-- A common kernel slice and equality of the two density ratios suffice
to transport central integration across a one-place change. -/
theorem CompatibleSlices.integrates [IsAffine K.toGrp.X.left] [LocallyOfFiniteType K.toGrp.X.hom]
    (hs : CompatibleSlices k π S S' T T' p M N q)
    (h : CentralSequence k π) (hK : IsTorus K.toGrp)
    (hB : IsConnectedReductive B) (hH : IsConnectedReductive H) (hdk : dk.IsHaarMeasure)
    (hf : ChartField L q) (hM : M 1 = 1) (hm : ∀ x y, M (x * y) = M x * M y)
    (hN : N 1 = 1) (hn : ∀ x y, N (x * y) = N x * N y)
    {R R' : ∀ r : Place F, Subgroup (PlaceGroupPoints F B r)}
    {P P' : ∀ r : Place F, Subgroup (PlaceGroupPoints F H r)}
    (hS : IsPlacewise S R) (hS' : IsPlacewise S' R') (hT : IsPlacewise T P) (hT' : IsPlacewise T' P')
    (cs : IsClosed (S : Set (AdelicGroupPoints F B)))
    (cs' : IsClosed (S' : Set (AdelicGroupPoints F B)))
    (ct : IsClosed (T : Set (AdelicGroupPoints F H)))
    (ct' : IsClosed (T' : Set (AdelicGroupPoints F H)))
    (ha : away S p = away S' p) (hd : away T p = away T' p)
    (hp : S' = T'.comap (AdelicGroupPoints.map F B H π).toMonoidHom)
    {a : Measure S} {a' : Measure S'} {b : Measure T} {b' : Measure T'}
    [a.IsHaarMeasure] [a'.IsHaarMeasure] [b.IsHaarMeasure] [b'.IsHaarMeasure]
    (hu : ∀ C : Set (away S p), IsCompact C → C ∈ 𝓝 1 → Agrees M q (atOnly S p) (atOnly S' p)
      (Subtype.val '' C) (a.map Subtype.val) (a'.map Subtype.val))
    (hv : ∀ E : Set (away T p), IsCompact E → E ∈ 𝓝 1 → Agrees N q (atOnly T p) (atOnly T' p)
      (Subtype.val '' E) (b.map Subtype.val) (b'.map Subtype.val))
    (i : Integrates k π dk (a.map Subtype.val) (b.map Subtype.val)) :
    Integrates k π dk (a'.map Subtype.val) (b'.map Subtype.val) := by
  have := (isClosed_away cs p).locallyCompactSpace
  have := (isClosed_away ct p).locallyCompactSpace
  let ν : Measure (away S p) := Measure.haar
  let δ : Measure (away T p) := Measure.haar
  obtain ⟨s⟩ := hS.onePlaceProduct cs (p := p) rfl a ν
  obtain ⟨s'⟩ := hS'.onePlaceProduct cs' ha.symm a' ν
  obtain ⟨t⟩ := hT.onePlaceProduct ct (p := p) rfl b δ
  obtain ⟨t'⟩ := hT'.onePlaceProduct ct' hd.symm b' δ
  obtain ⟨κ,⟨z⟩⟩ := onePlaceProduct_top dk p
  obtain ⟨C,hc,hc'⟩ := exists_compact_mem_nhds (1 : away S p)
  obtain ⟨E,he,he'⟩ := exists_compact_mem_nhds (1 : away T p)
  obtain ⟨c,hi⟩ := h.exists_smul_integrates hK hB hH hdk cs' ct' hp a' b'
  rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable] at hi
  have heq := hs.scale h hK hB hH hdk s s' t t' z hf hM hm hN hn hc hc' he he'
    (hu C hc hc') (hv E he he') i c hi
  rw [heq, one_smul] at hi
  exact hi

end Langlands.Stabilization.TwistedElliptic.TraceDensity
