import Langlands.Stabilization.TwistedElliptic.TraceDensityBallLimit
import Mathlib.Topology.MetricSpace.Thickening

/-! # Lower volume bounds on small open sets -/

noncomputable section

open MeasureTheory Topology Filter Metric
open scoped ENNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

variable {E G : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace G]

/-- An asymptotic lower bound, uniform over all open sets in a shrinking neighborhood. -/
def BoundsOpenVolume (f : E → G) (ν : Measure E) (m : Measure G) (b : ℝ) : Prop :=
  ∀ q : ℝ, 1 < q → ∃ δ : ℝ, 0 < δ ∧ ∀ D : Set E, IsOpen D → D ⊆ ball 0 δ →
    b * (ν D).toReal ≤ q * (m (f '' D)).toReal

variable [BorelSpace E] [ProperSpace E] [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [BorelSpace G] [SecondCountableTopology G]
  {f : E → G} {ν : Measure E} {m : Measure G} [ν.IsAddHaarMeasure] [m.IsHaarMeasure] [SFinite m]

set_option maxHeartbeats 500000 in
theorem HasBallControl.boundsOpenVolume (h : HasBallControl f ν) {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn f (ball 0 R)) (hi : Set.InjOn f (ball 0 R))
    (ho : ∀ D, IsOpen D → D ⊆ ball 0 R → IsOpen (f '' D))
    {b : ℝ} (hb : 0 < b) (hl : Tendsto (fun r => (m (f '' ball 0 r)).toReal /
      (ν (ball 0 r)).toReal) (𝓝[>] (0 : ℝ)) (𝓝 b)) : BoundsOpenVolume f ν m b := by
  intro q hq
  obtain ⟨c, hcp, hscale, _, δ, hd, hlaw⟩ := h q hq
  let t := min (R / 2) δ
  have tp : 0 < t := by unfold t; positivity
  have tr : t < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have td : t ≤ δ := min_le_right _ _
  refine ⟨t, tp, fun D hD hDt => ?_⟩
  have hDR := hDt.trans (ball_subset_ball tr.le)
  have hdf : ν D ≠ ∞ := (measure_mono hDt).trans_lt measure_ball_lt_top |>.ne
  have hmf : m (f '' D) ≠ ∞ :=
    ((measure_mono (Set.image_mono (hDt.trans ball_subset_closedBall))).trans_lt
      ((isCompact_closedBall (0 : E) t).image_of_continuousOn
        (hc.mono (closedBall_subset_ball tr))).measure_lt_top).ne
  rw [mul_comm b, ← le_div_iff₀ hb]
  by_contra! hlt
  have hlt' : ENNReal.ofReal (q * (m (f '' D)).toReal / b) < ν D := by
    have : 0 < q := one_pos.trans hq
    have hdpos : 0 < (ν D).toReal := lt_of_le_of_lt (by positivity) hlt
    simpa only [ENNReal.ofReal_toReal hdf] using (ENNReal.ofReal_lt_ofReal_iff hdpos).2 hlt
  obtain ⟨C, hCD, hC, hltC⟩ := hD.exists_lt_isCompact hlt'
  obtain ⟨u, hu, hthin⟩ := hC.exists_thickening_subset_open hD hCD
  let U := thickening (u / 2) C
  have hu' : 0 < u / 2 := half_pos hu
  have hUD : U ⊆ D := (thickening_mono (half_le_self hu.le) C).trans hthin
  have hltU : q * (m (f '' D)).toReal / b < (ν U).toReal := by
    have huf := ((measure_mono hUD).trans_lt (lt_top_iff_ne_top.mpr hdf)).ne
    have hlt'' := hltC.trans_le (measure_mono (self_subset_thickening hu' C))
    have hnn : 0 ≤ q * (m (f '' D)).toReal / b := by
      have : 0 < q := one_pos.trans hq
      positivity
    simpa only [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_strict_mono huf hlt''
  apply (not_le_of_gt ((div_lt_iff₀ hb).mp hltU))
  apply le_of_tendsto (hl.const_mul (ν U).toReal)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds tp),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos hu' hcp))] with r hr hr' hru
  have hp : 0 < r := hr
  have hrt : r < t := hr'
  have hhigh := ball_upper f ν m (D := D) (U := U) (W := f '' ball 0 r) (h := c * r)
    isOpen_thickening (ho _ isOpen_ball (ball_subset_ball (hrt.trans tr).le))
    (hc.mono (hUD.trans hDR)) (ho _ hD hDR) (hi.mono hDR) (by
      rintro x hx _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hn⟩ := (hlaw x (ball_subset_ball td (hDt (hUD hx))) y
        (ball_subset_ball (hrt.le.trans td) hy)).1
      have hb' := hn.trans_lt (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hcp)
      refine ⟨z, hthin ?_, hz, mem_ball.mpr hb'⟩
      have hz' : z ∈ thickening (u/2) U := mem_thickening_iff.mpr
        ⟨x, hx, by rw [dist_comm]; exact hb'.trans ((lt_div_iff₀' hcp).mp hru)⟩
      simpa only [add_halves] using thickening_thickening_subset (u/2) (u/2) C hz')
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top measure_ball_ne_top hmf) hhigh
  simp only [ENNReal.toReal_mul] at hh
  have hrν := ENNReal.toReal_pos (measure_ball_pos ν 0 hp).ne' measure_ball_ne_top
  rw [← mul_div_assoc, div_le_iff₀ hrν, mul_comm (ν U).toReal]
  exact hh.trans ((mul_le_mul_of_nonneg_right (hscale r hp) ENNReal.toReal_nonneg).trans_eq (by ring))

end Langlands.Stabilization.TwistedElliptic.TraceDensity
