import Langlands.TraceFormula.Ordinary.OutsideRankOne
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Unitary meromorphic ratios on the spectral axis -/

noncomputable section
set_option autoImplicit false
open Langlands.GMFamily Filter Classical MeasureTheory
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideEstimate

variable {f g : ℝ → ℂ} {d : Set ℝ} {p t : ℝ}

/-- Fill removable singularities on the unitary axis using meromorphic normal form. -/
def phase (f : ℝ → ℂ) : ℝ → ℂ := toMeromorphicNFOn f Set.univ

private theorem norm_one_at (hd : Dense d) (hu : ∀ t ∈ d, ‖f t‖ = 1)
    (h : ContinuousAt f t) : ‖f t‖ = 1 := by
  have : (𝓝[d] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd t)
  apply tendsto_nhds_unique (h.norm.tendsto.mono_left (show 𝓝[d] t ≤ 𝓝 t from nhdsWithin_le_nhds))
  exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx => (hu x hx).symm)

/-- A meromorphic function of modulus one on a dense set has neither poles
nor zeros in its normal form. -/
theorem analytic_phase (hf : MeromorphicOn f Set.univ) (hd : Dense d)
    (hu : ∀ t ∈ d, ‖f t‖ = 1) : AnalyticOnNhd ℝ (phase f) Set.univ ∧ ∀ t, ‖phase f t‖ = 1 := by
  have hn (x : ℝ) : ∀ᶠ y in 𝓝[≠] x, ‖f y‖ = 1 := by
    filter_upwards [(hf x (Set.mem_univ _)).eventually_analyticAt] with y hy
    exact norm_one_at hd hu hy.continuousAt
  have ha : AnalyticOnNhd ℝ (phase f) Set.univ := by
    intro x hx
    unfold phase
    rw [← (meromorphicNFOn_toMeromorphicNFOn f Set.univ hx).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hf hx]
    by_contra! h
    have ht := tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg h)
    obtain ⟨y, he, hl⟩ := ((hn x).and (ht.eventually (eventually_gt_atTop 1))).exists
    exact (lt_irrefl (1 : ℝ)) (he ▸ hl)
  refine ⟨ha, fun x => ?_⟩
  have ht := ((ha x (Set.mem_univ _)).continuousAt.norm.tendsto.mono_left
    (show 𝓝[≠] x ≤ 𝓝 x from nhdsWithin_le_nhds))
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [hf.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ x), hn x] with y hy he
  exact (congrArg norm hy |>.trans he).symm

theorem phase_eq (hf : MeromorphicOn f Set.univ) (ha : AnalyticOnNhd ℝ (phase f) Set.univ)
    (ht : ContinuousAt f t) : phase f t = f t := by
  have h := (ha t (Set.mem_univ _)).continuousAt
  apply tendsto_nhds_unique (h.tendsto.mono_left (show 𝓝[≠] t ≤ 𝓝 t from nhdsWithin_le_nhds))
  exact (ht.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (hf.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ t)).symm

theorem periodic_phase (hf : MeromorphicOn f Set.univ) (ha : AnalyticOnNhd ℝ (phase f) Set.univ)
    (hp : Function.Periodic f p) : Function.Periodic (phase f) p := by
  intro x
  have ht : Tendsto (fun y : ℝ => y + p) (𝓝[≠] x) (𝓝[≠] (x + p)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.add continuous_const).tendsto x)), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun e => hy (add_right_cancel e)
  apply tendsto_nhds_unique (((ha (x + p) (Set.mem_univ _)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).comp ht)
  apply ((ha x (Set.mem_univ _)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [ht.eventually (hf.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ _)),
    hf.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ x)] with y h₁ h₂
  exact h₂.trans ((hp y).symm.trans h₁.symm)

/-- A constant multiple of the logarithmic derivative after removing singularities. -/
def phaseSlope (c : ℂ) (f : ℝ → ℂ) (t : ℝ) : ℂ := c * (deriv (phase f) t / phase f t)

theorem analytic_phaseSlope (ha : AnalyticOnNhd ℝ (phase f) Set.univ)
    (hu : ∀ t, ‖phase f t‖ = 1) (c : ℂ) : AnalyticOnNhd ℝ (phaseSlope c f) Set.univ := by
  intro t ht
  have hn : phase f t ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  exact analyticAt_const.mul ((ha t ht).deriv.div (ha t ht) hn)

theorem periodic_estimate (ha : AnalyticOnNhd ℝ g Set.univ)
    (hp : Function.Periodic g p) (hn : p ≠ 0) : AnalyticEstimate g := by
  obtain ⟨C, hc⟩ := (hp.isBounded_of_continuous hn ha.continuous).exists_norm_le
  refine AnalyticEstimate.of_polynomial ha (C := C) (d := 0) (fun x => ?_)
  simpa using hc (g x) (Set.mem_range_self x)

theorem periodic_phaseSlope (hp : Function.Periodic (phase f) p) (c : ℂ) :
    Function.Periodic (phaseSlope c f) p := by
  have he : (fun t => phase f (t + p)) = phase f := funext hp
  intro t
  unfold phaseSlope
  rw [hp t, ← deriv_comp_add_const, he]

private theorem shift_half_deriv (h : DifferentiableAt ℝ f t) :
    deriv (fun v : ℝ => shift f t (v / 2)) 0 = deriv f t / (2 * f t) := by
  have hd : HasDerivAt (fun v : ℝ => t + v / 2) (1 / 2) 0 :=
    ((hasDerivAt_id (0 : ℝ)).div_const 2).const_add t
  have h' := h.hasDerivAt.scomp_of_eq 0 hd (by simp)
  change deriv (fun v : ℝ => (f t)⁻¹ * (f ∘ (fun w : ℝ => t + w / 2)) v) 0 = _
  rw [(h'.const_mul _).deriv, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Equality of logarithmic derivatives on the regular set only needs
agreement of the underlying functions near each regular point. -/
theorem phaseSlope_eq (hf : MeromorphicOn f Set.univ) (ha : AnalyticOnNhd ℝ (phase f) Set.univ)
    (hd : IsOpen d) (hc : ∀ x ∈ d, ContinuousAt f x) (ht : t ∈ d) (c : ℂ) :
    phaseSlope c f t = c * (deriv f t / f t) := by
  have he : phase f =ᶠ[𝓝 t] f :=
    eventually_of_mem (hd.mem_nhds ht) fun x hx => phase_eq hf ha (hc x hx)
  rw [phaseSlope, he.deriv_eq, he.eq_of_nhds]

variable {E : Type*} {P : Finset E} {D : E → Set ℝ} {s : Factors E} {β : E}

/-- Opposite to positive ratio in a single chamber coordinate. -/
def oppositeRatio (s : Factors E) (β : E) : ℝ → ℂ := s.neg β / s.pos β

theorem localSlope_eq (hs : Regular P D s) (hβ : β ∈ P) (ht : t ∈ D β) :
    localSlope s β t = (1 / 2 : ℂ) * (deriv (oppositeRatio s β) t / oppositeRatio s β t) := by
  obtain ⟨hd, hn, he, hm⟩ := hs β hβ t ht
  rw [localSlope, shift_half_deriv he, shift_half_deriv hd, oppositeRatio,
    (he.hasDerivAt.div hd.hasDerivAt hn).deriv, Pi.div_apply]
  field_simp

/-- The scalar local estimate for a periodic meromorphic quotient of equal
modulus factors. Periods may depend on the root. -/
theorem localSlope_periodic (hs : Regular P D s) (hD : ∀ β ∈ P, IsOpen (D β) ∧ Dense (D β))
    (hm : ∀ β ∈ P, MeromorphicOn (oppositeRatio s β) Set.univ)
    (hu : ∀ β ∈ P, ∀ t ∈ D β, ‖s.neg β t‖ = ‖s.pos β t‖)
    (hp : ∀ β ∈ P, ∃ p ≠ 0, Function.Periodic (oppositeRatio s β) p) :
    SlopeEstimate P D (localSlope s) (fun β => phaseSlope (1 / 2) (oppositeRatio s β)) := by
  intro β hβ
  obtain ⟨ho, hd⟩ := hD β hβ
  have hn : ∀ t ∈ D β, ‖oppositeRatio s β t‖ = 1 := by
    intro t ht
    rw [oppositeRatio, Pi.div_apply, norm_div, hu β hβ t ht,
      div_self (norm_ne_zero_iff.mpr (hs β hβ t ht).2.1)]
  obtain ⟨ha, he⟩ := analytic_phase (hm β hβ) hd hn
  obtain ⟨p, hne, hper⟩ := hp β hβ
  have hper' := periodic_phase (hm β hβ) ha hper
  refine ⟨periodic_estimate (analytic_phaseSlope ha he _) (periodic_phaseSlope hper' _) hne, ?_⟩
  intro t ht
  refine (localSlope_eq hs hβ ht).trans (phaseSlope_eq (hm β hβ) ha ho ?_ ht _).symm
  intro x hx
  obtain ⟨h1, h2, h3, -⟩ := hs β hβ x hx
  exact (h3.div h1 h2).continuousAt

theorem fixedSlope_eq (hs : Regular P D s) (hβ : β ∈ P) (ht : t ∈ D β) :
    fixedSlope s β t = (-1 : ℂ) * (deriv (s.pos β) t / s.pos β t) := by
  obtain ⟨hd, hn, -⟩ := hs β hβ t ht
  have h : HasDerivAt (fun v : ℝ => s.pos β (t + v)) (deriv (s.pos β) t) 0 := by
    have h' : HasDerivAt (fun v : ℝ => t + v) 1 0 := (hasDerivAt_id _).const_add t
    have hc := hd.hasDerivAt.scomp_of_eq 0 h' (by simp)
    rw [one_smul] at hc
    exact hc
  have hs' : HasDerivAt (shift (s.pos β) t) ((s.pos β t)⁻¹ * deriv (s.pos β) t) 0 :=
    h.const_mul _
  have h0 := (shift_normalized hd hn).2
  have he := (hs'.inv (by rw [h0]; exact one_ne_zero)).deriv
  change deriv (shift (s.pos β) t)⁻¹ 0 = _
  rw [he, h0]
  simp [div_eq_mul_inv, mul_comm]

/-- Weighted total variation of the analytic representative on the real axis. -/
def WeightedVariation (f : ℝ → ℂ) : Prop :=
  ∃ N : ℕ, Integrable (fun x => ‖deriv (phase f) x‖ / (1 + ‖x‖) ^ N) Measure.addHaar

theorem fixedSlope_unitary (hs : Regular P D s) (hD : ∀ β ∈ P, IsOpen (D β) ∧ Dense (D β))
    (hm : ∀ β ∈ P, MeromorphicOn (s.pos β) Set.univ)
    (hu : ∀ β ∈ P, ∀ t ∈ D β, ‖s.pos β t‖ = 1)
    (hv : ∀ β ∈ P, WeightedVariation (s.pos β)) :
    SlopeEstimate P D (fixedSlope s) (fun β => phaseSlope (-1) (s.pos β)) := by
  intro β hβ
  obtain ⟨ho, hd⟩ := hD β hβ
  obtain ⟨ha, he⟩ := analytic_phase (hm β hβ) hd (hu β hβ)
  obtain ⟨N, hN⟩ := hv β hβ
  refine ⟨⟨analytic_phaseSlope ha he _, N, ?_⟩, ?_⟩
  · simpa only [phaseSlope, norm_mul, norm_neg, norm_one, one_mul, norm_div, he, div_one] using hN
  · intro t ht
    exact (fixedSlope_eq hs hβ ht).trans (phaseSlope_eq (hm β hβ) ha ho
      (fun x hx => (hs β hβ x hx).1.continuousAt) ht _).symm

end Langlands.TraceFormula.Ordinary.OutsideRatios
