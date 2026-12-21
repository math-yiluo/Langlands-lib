import Langlands.TraceFormula.Ordinary.OutsideUnitary
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Polynomial critical point counts imply weighted variation -/

noncomputable section
set_option autoImplicit false
open Filter Classical MeasureTheory MeasureTheory.Measure Set

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

section RealVariation
variable {g v : ℝ → ℝ} {a b : ℝ}

private theorem variation_piece (hd : ∀ x, HasDerivAt g (v x) x)
    (hc : Continuous v) (hb : ∀ x, |g x| ≤ 1) (hab : a ≤ b)
    (hn : ∀ x ∈ Ioo a b, v x ≠ 0) : (∫ x in a..b, |v x|) ≤ 2 := by
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hi : IntervalIntegrable (fun x => |v x|) volume a b := hc.abs.intervalIntegrable _ _
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp (hb a)
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp (hb b)
  by_cases h : ∀ x ∈ Ioo a b, 0 ≤ v x
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg.continuousOn
      (fun x hx => (abs_of_nonneg (h x hx)).symm ▸ hd x) hi]
    linarith
  · push Not at h
    obtain ⟨y, hy, hneg⟩ := h
    have hh (x) (hx : x ∈ Ioo a b) : v x ≤ 0 := by
      by_contra! hp
      obtain ⟨z, hz, he⟩ := isPreconnected_Ioo.intermediate_value hy hx hc.continuousOn
        (show (0 : ℝ) ∈ Icc (v y) (v x) from ⟨hneg.le, hp.le⟩)
      exact hn z hz he
    have he (x) (hx : x ∈ Ioo a b) : HasDerivAt (-g) |v x| x := by
      rw [abs_of_nonpos (hh x hx)]
      exact (hd x).neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hg.neg.continuousOn he hi,
      Pi.neg_apply, Pi.neg_apply]
    linarith

/-- Split at the critical points of a bounded real component. -/
theorem variation_finset (hd : ∀ x, HasDerivAt g (v x) x)
    (hc : Continuous v) (hb : ∀ x, |g x| ≤ 1) (hab : a ≤ b)
    (s : Finset ℝ) (hs : ∀ x ∈ Ioo a b, v x = 0 → x ∈ s) :
    (∫ x in a..b, |v x|) ≤ 2 * (s.card + 1 : ℝ) := by
  induction s using Finset.induction_on_max generalizing b with
  | empty =>
    simpa using variation_piece hd hc hb hab (fun x hx he => Finset.notMem_empty x (hs x hx he))
  | insert t s ht ih =>
    have hts : t ∉ s := fun h => lt_irrefl _ (ht t h)
    rw [Finset.card_insert_of_notMem hts, Nat.cast_add, Nat.cast_one]
    by_cases hm : t ∈ Ioo a b
    · have h₁ := ih hm.1.le (fun x hx he =>
        (Finset.mem_insert.mp (hs x ⟨hx.1, hx.2.trans hm.2⟩ he)).resolve_left hx.2.ne)
      have h₂ := variation_piece hd hc hb hm.2.le (fun x hx he => by
        have hi := (Finset.mem_insert.mp (hs x ⟨hm.1.trans hx.1, hx.2⟩ he)).resolve_left hx.1.ne'
        exact (ht x hi).not_ge hx.1.le)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc.abs.intervalIntegrable a t)
        (hc.abs.intervalIntegrable t b)]
      linarith
    · have h₁ := ih hab (fun x hx he =>
        (Finset.mem_insert.mp (hs x hx he)).resolve_left (fun heq => hm (heq ▸ hx)))
      linarith

end RealVariation

/-- A finite set of polynomial size covers all stationary points of both
real components on each symmetric interval. -/
def CriticalBound (g : ℝ → ℂ) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ n : ℕ, ∃ s : Finset ℝ,
    (s.card : ℝ) ≤ C * (1 + n) ^ d ∧
      ∀ x ∈ Ioo (-(1 + n : ℝ)) (1 + n : ℝ),
        (deriv g x).re = 0 ∨ (deriv g x).im = 0 → x ∈ s

variable {g : ℝ → ℂ}

theorem variation_interval (ha : AnalyticOnNhd ℝ g univ) (hu : ∀ x, ‖g x‖ = 1)
    {a b : ℝ} (hab : a ≤ b) (s : Finset ℝ)
    (hs : ∀ x ∈ Ioo a b, (deriv g x).re = 0 ∨ (deriv g x).im = 0 → x ∈ s) :
    (∫ x in Icc a b, ‖deriv g x‖) ≤ 4 * (s.card + 1 : ℝ) := by
  have hd (x : ℝ) := (ha x trivial).differentiableAt.hasDerivAt
  have hc : Continuous (deriv g) := continuous_iff_continuousAt.mpr
    fun x => (ha x trivial).deriv.continuousAt
  have hr : Continuous (fun x => (deriv g x).re) := Complex.continuous_re.comp hc
  have hi : Continuous (fun x => (deriv g x).im) := Complex.continuous_im.comp hc
  have hr' := variation_finset (g := fun x => (g x).re)
    (fun x => Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd x)) hr
    (fun x => (Complex.abs_re_le_norm _).trans_eq (hu x)) hab s
    (fun x hx he => hs x hx (Or.inl he))
  have hi' := variation_finset (g := fun x => (g x).im)
    (fun x => Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hd x)) hi
    (fun x => (Complex.abs_im_le_norm _).trans_eq (hu x)) hab s
    (fun x hx he => hs x hx (Or.inr he))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  refine (intervalIntegral.integral_mono_on hab (hc.norm.intervalIntegrable a b)
    ((hr.abs.add hi.abs).intervalIntegrable a b) (fun x _ => Complex.norm_le_abs_re_add_abs_im _)).trans ?_
  simp only [Pi.add_apply]
  rw [intervalIntegral.integral_add (hr.abs.intervalIntegrable a b) (hi.abs.intervalIntegrable a b)]
  exact (add_le_add hr' hi').trans_eq (by ring)

/-- Use two more powers of decay than the degree of the counting bound. -/
theorem CriticalBound.weighted (h : CriticalBound g) (ha : AnalyticOnNhd ℝ g univ)
    (hu : ∀ x, ‖g x‖ = 1) :
    ∃ N : ℕ, Integrable (fun x => ‖deriv g x‖ / (1 + ‖x‖) ^ N) Measure.addHaar := by
  obtain ⟨C, d, hC, hs⟩ := h
  let f := fun x : ℝ => ‖deriv g x‖ / (1 + ‖x‖) ^ (d + 2)
  have hc : Continuous (deriv g) := continuous_iff_continuousAt.mpr
    fun x => (ha x trivial).deriv.continuousAt
  have hf : Continuous f := hc.norm.div (by fun_prop) (fun x => by positivity)
  let I := fun n : ℕ => Icc (-(1 + n : ℝ)) (1 + n : ℝ)
  let S := fun n : ℕ => I n ∩ {x | (n : ℝ) ≤ ‖x‖}
  have hs' (n) : IsCompact (S n) := isCompact_Icc.inter_right
    (isClosed_le continuous_const continuous_norm)
  have hU : (⋃ n, S n) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⌊‖x‖⌋₊, ?_, Nat.floor_le (norm_nonneg x)⟩
    apply abs_le.mp
    rw [← Real.norm_eq_abs, add_comm]
    exact (Nat.lt_floor_add_one _).le
  have hi (n) : IntegrableOn f (S n) volume := hf.continuousOn.integrableOn_compact (hs' n)
  have he (n : ℕ) : (∫ x in S n, ‖f x‖) ≤ 4 * (C + 1) * (1 / (1 + n : ℝ) ^ 2) := by
    obtain ⟨s, hcard, ht⟩ := hs n
    have hI : IntegrableOn (fun x => ‖deriv g x‖) (I n) volume :=
      hc.norm.continuousOn.integrableOn_compact isCompact_Icc
    have hw : (1 : ℝ) ≤ (1 + n : ℝ) ^ d := one_le_pow₀ (by simp)
    calc
      _ ≤ ∫ x in S n, ‖deriv g x‖ / (1 + n : ℝ) ^ (d + 2) := by
        refine setIntegral_mono_on (hi n).norm
          ((hI.mono_set inter_subset_left).div_const _) (hs' n).measurableSet ?_
        intro x hx
        dsimp only [f]
        rw [Real.norm_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (pow_le_pow_left₀ (by positivity) (add_le_add_right hx.2 _) _)
      _ ≤ (∫ x in I n, ‖deriv g x‖) / (1 + n : ℝ) ^ (d + 2) := by
        rw [integral_div]
        exact div_le_div_of_nonneg_right (setIntegral_mono_set hI
          (ae_of_all _ (fun _ => norm_nonneg _)) (ae_of_all _ fun _ hx => hx.1)) (by positivity)
      _ ≤ (4 * ((s.card : ℝ) + 1)) / (1 + n : ℝ) ^ (d + 2) :=
        div_le_div_of_nonneg_right (variation_interval ha hu (by linarith) s ht) (by positivity)
      _ ≤ (4 * ((C + 1) * (1 + n : ℝ) ^ d)) / (1 + n : ℝ) ^ (d + 2) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  have hp : Summable (fun n : ℕ => 1 / (1 + n : ℝ) ^ 2) := by
    have h' := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
      (show 1 < (2 : ℕ) by decide))
    simpa [add_comm] using h'
  have hm := integrableOn_iUnion_of_summable_integral_norm hi
    ((hp.mul_left (4 * (C + 1))).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) he)
  rw [hU, integrableOn_univ] at hm
  refine ⟨d + 2, ?_⟩
  rw [isAddLeftInvariant_eq_smul Measure.addHaar (volume : Measure ℝ)]
  exact hm.smul_measure_nnreal

/-- A constant unitary phase needs no critical point bound. -/
theorem weightedVariation_of_critical {f : ℝ → ℂ}
    (ha : AnalyticOnNhd ℝ (phase f) univ) (hu : ∀ x, ‖phase f x‖ = 1)
    (h : (∃ c, ∀ x, phase f x = c) ∨ CriticalBound (phase f)) : WeightedVariation f := by
  rcases h with ⟨c, hc⟩ | h
  · have he : phase f = fun _ => c := funext hc
    exact ⟨0, by simp [he]⟩
  · exact h.weighted ha hu

end Langlands.TraceFormula.Ordinary.OutsideRatios
