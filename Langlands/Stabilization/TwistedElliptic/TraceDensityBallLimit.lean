import Langlands.Stabilization.TwistedElliptic.TraceDensityBallBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Positive local Haar density from control of the group law -/

noncomputable section

open MeasureTheory Topology Filter Metric
open scoped ENNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

set_option maxHeartbeats 500000

private theorem positive_limit {a : ℝ → ℝ} (ha : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < a r)
    (h : ∀ q : ℝ, 1 < q → ∃ k : ℝ, 0 < k ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), a r ≤ q^2 * k ∧ k ≤ q^2 * a r) :
    ∃ b, 0 < b ∧ Tendsto a (𝓝[>] 0) (𝓝 b) := by
  have hc : Cauchy ((𝓝[>] (0 : ℝ)).map (fun r => Real.log (a r))) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    let q := Real.exp (ε / 5)
    have hq : 1 < q := Real.one_lt_exp_iff.mpr (by positivity)
    obtain ⟨k, hk, he⟩ := h q hq
    refine ⟨Set.Icc (Real.log k - 2 * (ε / 5)) (Real.log k + 2 * (ε / 5)), ?_, ?_⟩
    · apply Filter.mem_map.mpr
      filter_upwards [ha, he] with r hr ht
      have hu := Real.log_le_log hr ht.1
      have hl := Real.log_le_log hk ht.2
      rw [Real.log_mul (by positivity) hk.ne', Real.log_pow, show Real.log q = ε / 5 from
        Real.log_exp _] at hu
      rw [Real.log_mul (by positivity) hr.ne', Real.log_pow, show Real.log q = ε / 5 from
        Real.log_exp _] at hl
      norm_num at hu hl
      exact ⟨by linarith, by linarith⟩
    · intro x hx y hy
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  obtain ⟨l, hl⟩ := cauchy_map_iff_exists_tendsto.mp hc
  refine ⟨Real.exp l, Real.exp_pos _, hl.rexp.congr' ?_⟩
  filter_upwards [ha] with r hr using Real.exp_log hr

variable {E G : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [Group G] (f : E → G) (ν : Measure E)

/-- One constant controls small coordinate displacements and the cost
of increasing radii for the additive measure. -/
def HasBallControl : Prop :=
  ∀ q : ℝ, 1 < q → ∃ c : ℝ, 0 < c ∧
    (∀ t : ℝ, 0 < t → (ν (ball (0 : E) (c * t))).toReal ≤ q * (ν (ball (0 : E) t)).toReal) ∧
    (∀ t : ℝ, 0 < t → ∃ u : ℝ, 0 < u ∧ ∀ x ∈ ball (0 : E) t, ball x u ⊆ ball 0 (c * t)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ ball (0 : E) δ, ∀ y ∈ ball (0 : E) δ,
      (∃ z, f z = f x * f y ∧ dist x z ≤ c * ‖y‖) ∧
      (∃ z, f z = (f x)⁻¹ * f y ∧ ‖z‖ ≤ c * dist x y)

private theorem ratio_ineq {A B C D L H q : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hC : 0 ≤ C) (hD : 0 < D) (hq : 0 < q)
    (h₁ : A * L ≤ H * C) (h₂ : D ≤ q * L) (h₃ : H ≤ q * B) :
    A / B ≤ q^2 * (C / D) := by
  rw [← mul_div_assoc, div_le_div_iff₀ hB hD]
  calc
    A * D ≤ A * (q * L) := mul_le_mul_of_nonneg_left h₂ hA
    _ = q * (A * L) := by ring
    _ ≤ q * (q * B * C) := mul_le_mul_of_nonneg_left
      (h₁.trans (mul_le_mul_of_nonneg_right h₃ hC)) hq.le
    _ = _ := by ring

variable [ProperSpace E] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  (m : Measure G) [ν.IsAddHaarMeasure] [m.IsHaarMeasure] [SFinite m]

theorem HasBallControl.limit (h : HasBallControl f ν) {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn f (ball 0 R)) (hi : Set.InjOn f (ball 0 R))
    (ho : ∀ t : ℝ, 0 < t → t < R → IsOpen (f '' ball 0 t)) :
    ∃ b : ℝ, 0 < b ∧ Tendsto (fun r => (m (f '' ball 0 r)).toReal / (ν (ball 0 r)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 b) := by
  have hfin {t : ℝ} (ht : t < R) : m (f '' ball 0 t) ≠ ∞ :=
    ((measure_mono (Set.image_mono ball_subset_closedBall)).trans_lt
      ((isCompact_closedBall (0 : E) t).image_of_continuousOn
        (hc.mono (closedBall_subset_ball ht))).measure_lt_top).ne
  have hpos {t : ℝ} (ht : 0 < t) (ht' : t < R) :
      0 < (m (f '' ball 0 t)).toReal :=
    ENNReal.toReal_pos ((ho t ht ht').measure_pos m
      ((nonempty_ball.mpr ht).image f)).ne' (hfin ht')
  have hν {t : ℝ} (ht : 0 < t) : 0 < (ν (ball (0 : E) t)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos ν 0 ht).ne' measure_ball_ne_top
  have hlt {t : ℝ} (ht : 0 < t) : Set.Iio t ∈ 𝓝[>] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)
  apply positive_limit
  · filter_upwards [self_mem_nhdsWithin, hlt hR] with r hr hr'
    exact div_pos (hpos hr hr') (hν hr)
  intro q hq
  have hq' : 0 < q := by linarith
  obtain ⟨c, cpos, hscale, hthick, δ, δpos, hlaw⟩ := h q hq
  have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0,
      0 < s ∧ s < R ∧ s < δ ∧ s / c < R ∧ s / c < δ ∧ c * s < R ∧ c * s < δ := by
    have ht₀ : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have ht : Tendsto (fun s : ℝ => s / c) (𝓝[>] 0) (𝓝 0) := by
      simpa using ht₀.div_const c
    have hm : Tendsto (fun s : ℝ => c * s) (𝓝[>] 0) (𝓝 0) := by
      simpa using ht₀.const_mul c
    filter_upwards [self_mem_nhdsWithin, hlt hR, hlt δpos,
      ht.eventually (gt_mem_nhds hR), ht.eventually (gt_mem_nhds δpos),
      hm.eventually (gt_mem_nhds hR), hm.eventually (gt_mem_nhds δpos)] with t a b d e g j k
    exact ⟨a, b, d, e, g, j, k⟩
  obtain ⟨s, sp, sr, sd, su, sud, sv, svd⟩ := hsmall.exists
  refine ⟨_, div_pos (hpos sp sr) (hν sp), ?_⟩
  obtain ⟨u, up, hu⟩ := hthick (s / c) (div_pos sp cpos)
  rw [mul_div_cancel₀ _ cpos.ne'] at hu
  obtain ⟨v, vp, hv⟩ := hthick s sp
  filter_upwards [hsmall, hlt (div_pos up cpos),
    hlt (mul_pos vp cpos)] with r hr hur hvr
  obtain ⟨rp, rr, rd, _⟩ := hr
  have low := ball_lower f ν m (D := ball 0 s) (V := ball 0 (c * s)) (l := r / c)
    isOpen_ball (ho r rp rr) (hc.mono (ball_subset_ball sv.le)) (ho s sp sr) (by
      intro y hy x hx
      have hx' := hv y hy (ball_subset_ball (le_of_lt ((div_lt_iff₀ cpos).mpr hvr)) hx)
      obtain ⟨z, hz, hn⟩ := (hlaw x (ball_subset_ball svd.le hx') y (ball_subset_ball sd.le hy)).2
      exact ⟨hx', z, mem_ball_zero_iff.mpr (hn.trans_lt
        ((lt_div_iff₀' cpos).mp (mem_ball.mp hx))), hz⟩)
  have high := ball_upper f ν m (D := ball 0 s) (U := ball 0 (s / c)) (h := c * r)
    isOpen_ball (ho r rp rr) (hc.mono (ball_subset_ball su.le)) (ho s sp sr)
    (hi.mono (ball_subset_ball sr.le)) (by
      rintro x hx _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hn⟩ := (hlaw x (ball_subset_ball sud.le hx) y (ball_subset_ball rd.le hy)).1
      have ht := hn.trans_lt (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) cpos)
      have hz' : dist z x < u := by
        rw [dist_comm]
        exact ht.trans ((lt_div_iff₀' cpos).mp hur)
      exact ⟨z, hu x hx (mem_ball.mpr hz'), hz, mem_ball.mpr ht⟩)
  have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top (hfin rr) measure_ball_ne_top) low
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top measure_ball_ne_top (hfin sr)) high
  simp only [ENNReal.toReal_mul] at hl hh
  have hdiv (t : ℝ) (tp : 0 < t) :
      (ν (ball (0 : E) t)).toReal ≤ q * (ν (ball 0 (t / c))).toReal := by
    simpa only [mul_div_cancel₀ _ cpos.ne'] using hscale (t / c) (div_pos tp cpos)
  constructor
  · exact ratio_ineq (hpos rp rr).le (hν rp) (hpos sp sr).le (hν sp) hq' hh
      (hdiv s sp) (hscale r rp)
  · apply ratio_ineq (hpos sp sr).le (hν sp) (hpos rp rr).le (hν rp) hq' _ (hdiv r rp) (hscale s sp)
    rwa [mul_comm, mul_comm _ (m (f '' ball 0 r)).toReal]

end Langlands.Stabilization.TwistedElliptic.TraceDensity
