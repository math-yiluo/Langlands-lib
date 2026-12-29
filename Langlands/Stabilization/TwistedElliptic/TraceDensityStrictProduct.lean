import Langlands.Stabilization.TwistedElliptic.TraceDensityBallLimit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Group.Ultra

/-! # Ball control from strict differentiability of multiplication -/

noncomputable section

open MeasureTheory Topology Filter Metric

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

variable (K : Type*) [NontriviallyNormedField K] {E G : Type*}
  [NormedAddCommGroup E] [NormedSpace K E] [Group G] [TopologicalSpace G]

/-- Local coordinates in which the group law has strict derivative addition. -/
def HasStrictProduct (f : E → G) : Prop :=
  f 0 = 1 ∧ ContinuousAt f 0 ∧ (∀ t : ℝ, 0 < t → f '' ball 0 t ∈ 𝓝 1) ∧
  (∃ R : ℝ, 0 < R ∧ Set.InjOn f (ball 0 R)) ∧
  ∃ p : E × E → E, p (0, 0) = 0 ∧
    HasStrictFDerivAt p (ContinuousLinearMap.fst K E E + ContinuousLinearMap.snd K E E) (0, 0) ∧
    ∀ᶠ z in 𝓝 ((0, 0) : E × E), f (p z) = f z.1 * f z.2

variable {K} {f : E → G} [IsTopologicalGroup G]

private theorem displacement (h : HasStrictProduct K f) {c ε : ℝ} (he : 0 < ε)
    (hclose : ∀ u v : E, ‖u - v‖ ≤ ε * ‖v‖ → ‖u‖ ≤ c * ‖v‖ ∧ ‖v‖ ≤ c * ‖u‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ ball (0 : E) δ, ∀ y ∈ ball (0 : E) δ,
      (∃ z, f z = f x * f y ∧ dist x z ≤ c * ‖y‖) ∧
      (∃ z, f z = (f x)⁻¹ * f y ∧ ‖z‖ ≤ c * dist x y) := by
  obtain ⟨h0, hc, ho, ⟨R, hR, hi⟩, p, hp0, hp, hmul⟩ := h
  obtain ⟨s, hs, hs'⟩ := hp.approximates_deriv_on_nhds (c := ⟨ε, he.le⟩) (Or.inr he)
  have hsmall : ∀ᶠ z : E × E in 𝓝 (0, 0),
      z ∈ s ∧ f (p z) = f z.1 * f z.2 ∧ p z ∈ ball 0 R := by
    have hpc := hp.continuousAt
    rw [ContinuousAt, hp0] at hpc
    exact (eventually_mem_set.mpr hs).and (hmul.and (hpc.eventually (ball_mem_nhds _ hR)))
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp hsmall
  rw [← ball_prod_same] at hr'
  have hest (x : E) (hx : x ∈ ball (0 : E) r) (hx' : x ∈ ball (0 : E) R)
      (y : E) (hy : y ∈ ball (0 : E) r) :
      f (p (x, y)) = f x * f y ∧ p (x, y) ∈ ball 0 R ∧
      dist x (p (x, y)) ≤ c * ‖y‖ ∧ ‖y‖ ≤ c * dist x (p (x, y)) := by
    obtain ⟨hxy, hm, hb⟩ := hr' (Set.mk_mem_prod hx hy)
    obtain ⟨hx0, hm0, hb0⟩ := hr' (Set.mk_mem_prod hx (mem_ball_self hr))
    have hx0' : p (x, 0) = x := hi hb0 hx' (by simpa [h0] using hm0)
    refine ⟨hm, hb, ?_⟩
    rw [dist_comm, dist_eq_norm]
    apply hclose
    have hh := hs' _ hxy _ hx0
    rw [hx0', show (x, y) - (x, (0 : E)) = (0, y) by ext <;> simp] at hh
    simpa [Prod.norm_def] using! hh
  have hdiv : Tendsto (fun z : E × E => (f z.1)⁻¹ * f z.2) (𝓝 (0, 0)) (𝓝 1) := by
    simpa [h0, Function.comp_def] using
      (hc.tendsto.comp (continuousAt_fst (p := ((0, 0) : E × E))).tendsto).inv.mul
      (hc.tendsto.comp (continuousAt_snd (p := ((0, 0) : E × E))).tendsto)
  obtain ⟨t, ht, ht'⟩ := Metric.mem_nhds_iff.mp (hdiv (ho r hr))
  rw [← ball_prod_same] at ht'
  refine ⟨min r (min R t), by positivity, fun x hx y hy => ?_⟩
  rw [mem_ball, lt_min_iff, lt_min_iff] at hx hy
  obtain ⟨hm, _, hn, _⟩ := hest x hx.1 hx.2.1 y hy.1
  refine ⟨⟨_, hm, hn⟩, ?_⟩
  obtain ⟨z, hz, hz'⟩ := ht' (Set.mk_mem_prod hx.2.2 hy.2.2)
  change f z = (f x)⁻¹ * f y at hz'
  obtain ⟨hm', hb', _, hn'⟩ := hest x hx.1 hx.2.1 z hz
  have hpy : p (x, z) = y := hi hb' hy.2.1 (by rw [hm', hz', mul_inv_cancel_left])
  exact ⟨z, hz', hpy ▸ hn'⟩

variable [MeasurableSpace E] (ν : Measure E)

theorem HasStrictProduct.ultrametric [IsUltrametricDist E] (h : HasStrictProduct K f) :
    HasBallControl f ν := by
  intro q hq
  refine ⟨1, one_pos, ?_, ?_, displacement h (ε := 1/2) (by norm_num) ?_⟩
  · intro t _
    rw [one_mul]
    exact le_mul_of_one_le_left ENNReal.toReal_nonneg hq.le
  · intro t ht
    refine ⟨t, ht, fun x hx y hy => ?_⟩
    rw [one_mul, mem_ball]
    exact (dist_triangle_max y x 0).trans_lt (max_lt hy hx)
  · intro u v huv
    rw [one_mul, one_mul]
    rw [← dist_eq_norm] at huv
    have hu := dist_triangle_max u v 0
    have hv := dist_triangle_max v u 0
    rw [dist_zero_right, dist_zero_right] at hu
    rw [dist_zero_right, dist_zero_right, dist_comm v u] at hv
    constructor
    · exact hu.trans (max_le (by linarith [norm_nonneg v]) le_rfl)
    · rcases le_max_iff.mp hv with hv' | hv'
      · linarith [norm_nonneg u]
      · exact hv'

theorem HasStrictProduct.archimedean [BorelSpace E] [ν.IsAddHaarMeasure]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (h : HasStrictProduct K f) :
    HasBallControl f ν := by
  intro q hq
  have ht : Tendsto (fun c : ℝ => c ^ Module.finrank ℝ E) (𝓝[>] 1) (𝓝 1) := by
    have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
    simpa using hid.pow (Module.finrank ℝ E)
  obtain ⟨c, hc, hcq⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (ht.eventually (gt_mem_nhds hq))).exists
  change 1 < c at hc
  have hc' : 0 < c := one_pos.trans hc
  refine ⟨c, hc', ?_, ?_, displacement h (ε := (c - 1) / c)
    (div_pos (sub_pos.mpr hc) hc') ?_⟩
  · intro t _
    rw [Measure.addHaar_ball_mul_of_pos ν 0 hc', ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_of_lt hcq) ENNReal.toReal_nonneg
  · intro t htp
    refine ⟨c * t - t, sub_pos.mpr (lt_mul_of_one_lt_left htp hc), fun x hx y hy => ?_⟩
    rw [mem_ball] at hx hy ⊢
    linarith [dist_triangle y x 0]
  · intro u v huv
    have h₁ := (abs_le.mp ((abs_norm_sub_norm_le u v).trans huv))
    have h₂ : (c - 1) / c ≤ c - 1 := div_le_self (by linarith) hc.le
    have h₃ := mul_le_mul_of_nonneg_left h₁.1 hc'.le
    rw [mul_neg, ← mul_assoc, mul_div_cancel₀ _ hc'.ne'] at h₃
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right h₂ (norm_nonneg v), h₁.2]
    · linarith

end Langlands.Stabilization.TwistedElliptic.TraceDensity
