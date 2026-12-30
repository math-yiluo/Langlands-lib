import Langlands.Stabilization.TwistedElliptic.TraceDensityChartField
import Langlands.Stabilization.TwistedElliptic.TraceDensityGram

/-! # Transport of a local normalization across two changes of chart -/

noncomputable section

open MeasureTheory Topology Filter Metric
open scoped ENNReal NNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

variable {B C K R : Type*} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
  [NontriviallyNormedField K] {n n' d : ℕ} {S : Subgroup B} {T : Subgroup C}
  {M : B → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin n) (Fin n) K}
  {M' : B → Matrix (Fin n') (Fin n') K} {N' : C → Matrix (Fin n') (Fin n') K}
  {c : Chart S M d} {a : Chart T N d} {c' : Chart S M' d} {a' : Chart T N' d}

private theorem density_mul (x y : K) (p : ℕ) :
    Real.sqrt (‖x * y‖ ^ p) = Real.sqrt (‖x‖ ^ p) * Real.sqrt (‖y‖ ^ p) := by
  rw [norm_mul, mul_pow, Real.sqrt_mul (by positivity)]

private theorem density_sq (x : K) (p : ℕ) :
    Real.sqrt (‖x ^ 2‖ ^ p) = ‖x‖ ^ p := by
  rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Real.sqrt_sq (by positivity)]

theorem RelatedBy.density_ratio [CommRing R] [Algebra K R] [Nontrivial R]
    {Q : Matrix (Fin d) (Fin d) R} (h : RelatedBy Q c.tangent a.tangent)
    (h' : RelatedBy Q c'.tangent a'.tangent) (p : ℕ)
    (ha : a.gram.det ≠ 0) (ha' : a'.gram.det ≠ 0) :
    c.density p / a.density p = c'.density p / a'.density p := by
  apply (div_eq_div_iff (a.density_pos p ha).ne' (a'.density_pos p ha').ne').mpr
  have he := h.cross_det h'
  have hr := congrArg (fun x : K => Real.sqrt (‖x‖ ^ p)) he
  simpa only [density_mul, Chart.gramOf_tangent, Chart.density] using hr

namespace Chart

theorem Transition.density [CompleteSpace K] {b : Chart S M d}
    {L : (Fin d → K) →L[K] (Fin d → K)} (h : c.Transition b L) (p : ℕ) :
    c.density p = ‖LinearMap.det L.toLinearMap‖ ^ p * b.density p := by
  have ht : c.tangent = combine b.tangent (LinearMap.toMatrix' L.toLinearMap) := by
    funext i
    rw [← c.differential_single, h.differential_eq, ContinuousLinearMap.comp_apply,
      b.differential_eq_sum]
    rfl
  unfold Chart.density
  rw [← c.gramOf_tangent, ht, b.gramOf_det_linear, density_mul, density_sq]

variable [MeasurableSpace S] [MeasurableSpace T]

/-- The ratio of the two local Haar volumes tends to the prescribed
trace-density ratio for this particular pair of parametrizations. -/
def Calibrated (c : Chart S M d) (a : Chart T N d) (p : ℕ) (m : Measure S) (l : Measure T) : Prop :=
  Tendsto (fun r => (m (c.param '' ball 0 r)).toReal / (l (a.param '' ball 0 r)).toReal)
    (𝓝[>] (0 : ℝ)) (𝓝 (c.density p / a.density p))

variable {m : Measure S} {l : Measure T} {p : ℕ}

theorem Calibrated.of_params [CommRing R] [Algebra K R] [Nontrivial R]
    (hcal : c'.Calibrated a' p m l) (hs : c.param = c'.param) (ht : a.param = a'.param)
    {Q : Matrix (Fin d) (Fin d) R} (h : RelatedBy Q c.tangent a.tangent)
    (h' : RelatedBy Q c'.tangent a'.tangent) (ha : a.gram.det ≠ 0) (ha' : a'.gram.det ≠ 0) :
    c.Calibrated a p m l := by
  unfold Calibrated
  rw [hs, ht, h.density_ratio h' p ha ha']
  exact hcal

omit [MeasurableSpace S] in
theorem tube_one_preimage (c : Chart S M d) (r : ℝ) :
    (Subtype.val : S → B) ⁻¹' c.tube {1} r = c.param '' ball 0 r := by
  ext x
  constructor
  · rintro ⟨y, hy, z, hz, he⟩
    obtain rfl : z = 1 := hz
    exact ⟨y, hy, Subtype.ext (by simpa using he.symm)⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, 1, rfl, (mul_one _).symm⟩

section Limit

variable [MeasurableSpace (Fin d → K)] [ProperSpace (Fin d → K)]
  {ν : Measure (Fin d → K)} [ν.IsAddHaarMeasure] {x y : ℝ}

theorem HasVolumeLimit.ratio (hc : c.HasVolumeLimit ν m x) (ha : a.HasVolumeLimit ν l y) :
    Tendsto (fun r => (m (c.param '' ball 0 r)).toReal / (l (a.param '' ball 0 r)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 (x / y)) := by
  apply (hc.2.div ha.2 ha.1.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h := ENNReal.toReal_pos (measure_ball_pos ν 0 hr).ne' measure_ball_ne_top
  exact div_div_div_cancel_right₀ h.ne' _ _

theorem calibrated_iff (hc : c.HasVolumeLimit ν m x) (ha : a.HasVolumeLimit ν l y) :
    c.Calibrated a p m l ↔ x / y = c.density p / a.density p := by
  refine ⟨fun h => tendsto_nhds_unique (hc.ratio ha) h, fun he => ?_⟩
  unfold Calibrated
  rw [← he]
  exact hc.ratio ha

end Limit

variable [IsTopologicalGroup B] [IsTopologicalGroup C]
  [BorelSpace S] [BorelSpace T] [SecondCountableTopology S] [SecondCountableTopology T]
  [m.IsHaarMeasure] [l.IsHaarMeasure] [SFinite m] [SFinite l]

/-- Calibrate a first pair by scaling the measure on the source. -/
theorem exists_calibrated (hf : ChartField K p) (m : Measure S) (l : Measure T)
    [m.IsHaarMeasure] [l.IsHaarMeasure] [SFinite m] [SFinite l]
    (hc : HasStrictProduct K c.param) (ha : HasStrictProduct K a.param)
    (hn : c.gram.det ≠ 0) (hn' : a.gram.det ≠ 0) :
    ∃ m' : Measure S, m'.IsHaarMeasure ∧ c.Calibrated a p m' l := by
  have : ProperSpace K := hf.1
  let : MeasurableSpace (Fin d → K) := borel _
  have : BorelSpace (Fin d → K) := ⟨rfl⟩
  let ν : Measure (Fin d → K) := Measure.addHaar
  obtain ⟨x, hx⟩ := c.exists_volumeLimit_of_control ν m (hf.control ν hc)
  obtain ⟨y, hy⟩ := a.exists_volumeLimit_of_control ν l (hf.control ν ha)
  have hxy := div_pos hx.1 hy.1
  have hd := div_pos (c.density_pos p hn) (a.density_pos p hn')
  let b : ℝ≥0 := ⟨c.density p / a.density p / (x / y), (div_pos hd hxy).le⟩
  have hb : 0 < b := div_pos hd hxy
  refine ⟨b • m, Measure.IsHaarMeasure.nnreal_smul m hb.ne', ?_⟩
  have he : (b : ℝ) * (x / y) = c.density p / a.density p := div_mul_cancel₀ _ hxy.ne'
  unfold Calibrated
  rw [← he]
  apply ((hx.ratio hy).const_mul (b : ℝ)).congr'
  filter_upwards with r
  rw [Measure.smul_apply, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul, mul_div_assoc]

/-- Agreement for one pair implies agreement for every pair in the
same representations, even when the dimensions were chosen independently. -/
theorem Calibrated.change {e : ℕ} {b : Chart S M e} {f : Chart T N e}
    (hf : ChartField K p) (hcal : b.Calibrated f p m l)
    (hM : M 1 = 1) (hm : ∀ x y, M (x * y) = M x * M y)
    (hN : N 1 = 1) (hn : ∀ x y, N (x * y) = N x * N y)
    (hc : c.gram.det ≠ 0) (ha : a.gram.det ≠ 0)
    (hb : b.gram.det ≠ 0) (hg : f.gram.det ≠ 0) :
    c.Calibrated a p m l := by
  have : ProperSpace K := hf.1
  obtain ⟨L, hL, hiL⟩ := exists_transition_same hc hb
  obtain rfl := dimension_eq L
  obtain ⟨J, hJ, hiJ⟩ := exists_transition_same ha hg
  let : MeasurableSpace (Fin d → K) := borel _
  have : BorelSpace (Fin d → K) := ⟨rfl⟩
  let ν : Measure (Fin d → K) := Measure.addHaar
  have h₁ := hf.control ν (c.hasStrictProduct hc hM hm)
  have h₂ := hf.control ν (a.hasStrictProduct ha hN hn)
  have h₃ := hf.control ν (b.hasStrictProduct hb hM hm)
  have h₄ := hf.control ν (f.hasStrictProduct hg hN hn)
  obtain ⟨x, hx⟩ := c.exists_volumeLimit_of_control ν m h₁
  obtain ⟨y, hy⟩ := a.exists_volumeLimit_of_control ν l h₂
  obtain ⟨x', hx'⟩ := b.exists_volumeLimit_of_control ν m h₃
  obtain ⟨y', hy'⟩ := f.exists_volumeLimit_of_control ν l h₄
  have he := (div_eq_div_iff hy'.1.ne' (f.density_pos p hg).ne').mp
    ((calibrated_iff hx' hy').mp hcal)
  apply (calibrated_iff hx hy).mpr
  apply (div_eq_div_iff hy.1.ne' (a.density_pos p ha).ne').mpr
  rw [hx.change hx' h₁ h₃ (hf.2.2 ν) (hf.expansion ν) L hL hiL,
    hy.change hy' h₂ h₄ (hf.2.2 ν) (hf.expansion ν) J hJ hiJ, hL.density, hJ.density]
  change x' * ‖LinearMap.det L.toLinearEquiv.toLinearMap‖ ^ p *
      (‖LinearMap.det J.toLinearEquiv.toLinearMap‖ ^ p * f.density p) =
    ‖LinearMap.det L.toLinearEquiv.toLinearMap‖ ^ p * b.density p *
      (y' * ‖LinearMap.det J.toLinearEquiv.toLinearMap‖ ^ p)
  linear_combination
    ‖LinearMap.det L.toLinearEquiv.toLinearMap‖ ^ p * ‖LinearMap.det J.toLinearEquiv.toLinearMap‖ ^ p * he

end Chart

end Langlands.Stabilization.TwistedElliptic.TraceDensity
