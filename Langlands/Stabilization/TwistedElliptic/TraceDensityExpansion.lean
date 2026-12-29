import Langlands.Stabilization.TwistedElliptic.TraceDensityLowerBound
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Group.Ultra

/-! # Comparing local volumes by linearizing the change of coordinates -/

noncomputable section

open MeasureTheory Topology Filter Metric
open scoped ENNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

variable {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]

/-- An upper bound on the radial expansion of a map that costs arbitrarily
little in the volume of balls. -/
def HasSmallBallExpansion (T : F → F) (μ : Measure F) : Prop :=
  ∀ q : ℝ, 1 < q → ∃ c : ℝ, 0 < c ∧
    (∀ t : ℝ, 0 < t → (μ (ball 0 (c * t))).toReal ≤ q * (μ (ball 0 t)).toReal) ∧
    ∀ᶠ y in 𝓝 0, ‖T y‖ ≤ c * ‖y‖

section Derivative

variable {K : Type*} [NontriviallyNormedField K] [NormedSpace K F]
  {T : F → F} (μ : Measure F)

omit [MeasurableSpace F] in
private theorem tangent_bound (h0 : T 0 = 0)
    (hd : HasFDerivAt T (ContinuousLinearMap.id K F) 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝 0, ‖T y - y‖ ≤ ε * ‖y‖ := by
  simpa [h0] using hd.isLittleO.def he

theorem HasSmallBallExpansion.ultrametric [IsUltrametricDist F] (h0 : T 0 = 0)
    (hd : HasFDerivAt T (ContinuousLinearMap.id K F) 0) : HasSmallBallExpansion T μ := by
  intro q hq
  refine ⟨1, one_pos, ?_, ?_⟩
  · intro t _
    rw [one_mul]
    exact le_mul_of_one_le_left ENNReal.toReal_nonneg hq.le
  · filter_upwards [tangent_bound h0 hd one_pos] with y hy
    rw [one_mul, ← dist_eq_norm] at hy
    rw [one_mul, ← dist_zero_right, ← dist_zero_right y]
    exact (dist_triangle_max (T y) y 0).trans (max_le (by simpa using hy) le_rfl)

theorem HasSmallBallExpansion.archimedean [BorelSpace F] [μ.IsAddHaarMeasure]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (h0 : T 0 = 0)
    (hd : HasFDerivAt T (ContinuousLinearMap.id K F) 0) : HasSmallBallExpansion T μ := by
  intro q hq
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have ht : Tendsto (fun x : ℝ => x ^ Module.finrank ℝ F) (𝓝[>] 1) (𝓝 1) := by
    simpa using hid.pow (Module.finrank ℝ F)
  obtain ⟨c, hc, hcq⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (ht.eventually (gt_mem_nhds hq))).exists
  change 1 < c at hc
  have hc' : 0 < c := one_pos.trans hc
  refine ⟨c, hc', ?_, ?_⟩
  · intro t _
    rw [Measure.addHaar_ball_mul_of_pos μ 0 hc', ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_of_lt hcq) ENNReal.toReal_nonneg
  · filter_upwards [tangent_bound h0 hd (sub_pos.mpr hc)] with y hy
    linarith [norm_sub_norm_le (T y) y]

end Derivative

variable {E G : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace G]
  [ProperSpace F] {μ : Measure F} [μ.IsAddHaarMeasure]
  {ν : Measure E} {m : Measure G} {f : E → G} {g : F → G} {b a : ℝ}

set_option maxHeartbeats 500000 in
/-- Compare a chart with a second chart after compensating for the linear
part of their transition by `L`. -/
theorem BoundsOpenVolume.compare (h : BoundsOpenVolume f ν m b)
    (hg : Tendsto (fun r => (m (g '' ball 0 r)).toReal / (μ (ball 0 r)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 a)) (hfin : ∀ᶠ r : ℝ in 𝓝[>] 0, m (g '' ball 0 r) ≠ ∞)
    {L : F → E} (hL : ContinuousAt L 0) (h0 : L 0 = 0) (ho : IsOpenMap L)
    {k : ℝ} (hk : ∀ r : ℝ, 0 < r → (ν (L '' ball 0 r)).toReal = k * (μ (ball 0 r)).toReal)
    {T : F → F} (hT : HasSmallBallExpansion T μ)
    (he : ∀ᶠ x in 𝓝 0, f (L x) = g (T x)) : b * k ≤ a := by
  have hq : ∀ᶠ q : ℝ in 𝓝[>] 1, b * k ≤ q * (q * a) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    change 1 < q at hq
    have qp : 0 < q := one_pos.trans hq
    obtain ⟨δ, hd, hd'⟩ := h q hq
    obtain ⟨c, cp, hs, hn⟩ := hT q hq
    have hct : Tendsto (fun r : ℝ => c * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
        simpa using hi.const_mul c
      · filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos cp hr
    rw [ContinuousAt, h0] at hL
    obtain ⟨t, tp, ht⟩ := Metric.mem_nhds_iff.mp
      (he.and (hn.and (hL.eventually (ball_mem_nhds _ hd))))
    apply ge_of_tendsto (((hg.comp hct).const_mul q).const_mul q)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds tp),
      hct.eventually hfin] with r hr hrt hf
    have rp : 0 < r := hr
    have htr := (ball_subset_ball (le_of_lt hrt)).trans ht
    have hle := hd' _ (ho (ball 0 r) isOpen_ball) (Set.image_subset_iff.mpr fun x hx =>
      (htr hx).2.2)
    rw [hk r rp, ← mul_assoc] at hle
    have hsub : f '' (L '' ball 0 r) ⊆ g '' ball 0 (c * r) := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨he', hn', _⟩ := htr hx
      exact ⟨T x, mem_ball_zero_iff.mpr (hn'.trans_lt
        (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) cp)), he'.symm⟩
    have hv (s : ℝ) (sp : 0 < s) :=
      ENNReal.toReal_pos (measure_ball_pos μ 0 sp).ne' measure_ball_ne_top
    change b * k ≤ q * (q * ((m (g '' ball 0 (c * r))).toReal / (μ (ball 0 (c * r))).toReal))
    have hm := ENNReal.toReal_mono hf (measure_mono hsub)
    apply (le_div_iff₀ (hv r rp)).mpr at hle
    refine hle.trans ?_
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ qp.le
    rw [← mul_div_assoc, div_le_div_iff₀ (hv r rp) (hv _ (mul_pos cp rp))]
    exact (mul_le_mul hm (hs r rp) ENNReal.toReal_nonneg ENNReal.toReal_nonneg).trans_eq (by ring)
  have ht : Tendsto (fun q : ℝ => q) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  simpa only [one_mul] using ge_of_tendsto (ht.mul (ht.mul_const a)) hq

end Langlands.Stabilization.TwistedElliptic.TraceDensity
