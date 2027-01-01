import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoOrbitalPairing
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoDiagonalSchwartz

/-! # Decay of a normalized split orbital integral for SL₂ -/

noncomputable section

open Matrix MeasureTheory Filter
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] (π : Uniformizer F)
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)
local notation "p" => (π.val : F)

/-- The logarithmic loss near coincident eigenvalues, including the constant term. -/
def orbitalLoss (t : diagonal F) : ℝ :=
  1 + max 0 (-Real.log ‖eigenGap t‖ / π.step)

omit [IsUltrametricDist F] in
theorem one_le_orbitalLoss (t : diagonal F) : 1 ≤ π.orbitalLoss t :=
  le_add_of_nonneg_right (le_max_left ..)

theorem length_le_cartanLevel (t : diagonal F) (q : Q) :
    π.length t ≤ π.cartanLevel (splitConjugacy (t,q)) := by
  let n := π.cartanLevel (splitConjugacy (t,q))
  have h : t.val ∈ (SLTwo.truncationData F).truncationSet (n * π.step) :=
    mem_diagonalCutoff (π.mem_cartanLevel (splitConjugacy (t,q)))
  rw [mem_truncationSet_iff_radius, cartanRadius_diagonal, Real.exp_le_exp,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) π.step_pos.le)] at h
  rwa [length_eq, div_le_iff₀ π.step_pos]

omit [IsUltrametricDist F] in
private theorem exp_step (n : ℕ) : Real.exp |(n : ℝ) * π.step| = ‖(p^n)⁻¹‖ := by
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) π.step_pos.le), step, mul_neg, Real.exp_neg,
    ← Real.log_pow, Real.exp_log (pow_pos (norm_pos_iff.mpr π.val.ne_zero) _), norm_inv, norm_pow]

theorem scaledWidth_le_loss {t : diagonal F} (hg : eigenGap t ≠ 0) (q : Q) :
    1 + π.scaledWidth q ≤ π.orbitalLoss t * ((π.cartanLevel (splitConjugacy (t,q)) : ℝ) + 1) := by
  let n := π.cartanLevel (splitConjugacy (t,q))
  have h := width_le_log_div (π.exp_step n).le hg (π.mem_cartanLevel (splitConjugacy (t,q)))
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr (inv_ne_zero (pow_ne_zero _ π.val.ne_zero)))
    (norm_ne_zero_iff.mpr hg), norm_inv, norm_pow, Real.log_inv, Real.log_pow] at h
  have he : π.scaledWidth q ≤ n + (-Real.log ‖eigenGap t‖) / π.step := by
    rw [scaledWidth, ← div_eq_inv_mul, ← mul_div_cancel_right₀ (n : ℝ) π.step_pos.ne',
      ← add_div, div_le_div_iff_of_pos_right π.step_pos]
    unfold step
    linarith
  let a := -Real.log ‖eigenGap t‖ / π.step
  calc
    _ ≤ 1 + (n + max 0 a) := add_le_add le_rfl (he.trans (add_le_add le_rfl (le_max_right ..)))
    _ ≤ (1 + max 0 a) * ((n : ℝ) + 1) := by
      linarith [mul_nonneg (le_max_left (0 : ℝ) a) (Nat.cast_nonneg (α := ℝ) n)]

variable [LocallyCompactSpace F]

omit [IsUltrametricDist F] in
theorem sqrt_discriminant (t : diagonal F) :
    Real.sqrt (normalizedAbs F (discriminant F t)) = normalizedAbs F (eigenGap t) := by
  rw [discriminant_eq_neg_gap_sq, normalizedAbs_eq_of_norm_eq (norm_neg _), sq,
    normalizedAbs_mul, Real.sqrt_mul_self (normalizedAbs_nonneg _)]

/-- The normalized majorant has a uniform mass bound on every split orbit. -/
def orbitalMajorant (t : diagonal F) (q : Q) : ℝ :=
  normalizedAbs F (eigenGap t) * π.radialDecay 2 (splitConjugacy (t,q))

theorem orbitalMajorant_nonneg (t : diagonal F) (q : Q) : 0 ≤ π.orbitalMajorant t q :=
  mul_nonneg (normalizedAbs_nonneg _) (π.radialDecay_nonneg _ _)

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) (hw : IsWeilQuotient F dg dt dq)

/-- Compact subgroup mass times the sum of the reciprocal squares. -/
def orbitalBound : ℝ :=
  (dg (integral F) * ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1)^2)).toReal

include ht hw in
private theorem orbital_shell_le {t : diagonal F} (hg : eigenGap t ≠ 0) (n : ℕ) :
    ENNReal.ofReal (normalizedAbs F (eigenGap t) * π.radialCoeff 2 n) *
      dq {q | π.cartanLevel (splitConjugacy (t,q)) = n} ≤
    dg (integral F) * ENNReal.ofReal (1 / ((n : ℝ) + 1)^2) := by
  let B := {q : Q | π.cartanLevel (splitConjugacy (t,q)) = n}
  by_cases hB : B.Nonempty
  swap
  · rw [show {q | π.cartanLevel (splitConjugacy (t,q)) = n} = ∅ from Set.not_nonempty_iff_eq_empty.mp hB]
    simp
  let a := (p^n)⁻¹ / eigenGap t
  have hsub : B ⊆ {q | quotientWidth q ≤ Real.log ‖a‖} := by
    intro q hq
    apply width_le_log_div (π.exp_step n).le hg
    exact π.cartanLevel_le.mp (le_of_eq hq)
  obtain ⟨q,hq⟩ := hB
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr (div_ne_zero (inv_ne_zero (pow_ne_zero _ π.val.ne_zero)) hg)
  have ha := (Real.log_nonneg_iff hp).mp ((quotientWidth_nonneg q).trans (hsub hq))
  refine le_trans (mul_le_mul_right (measure_mono hsub) _) ?_
  rw [eq_sliceMeasure dg dt dq ht hw, sliceMeasure_width_volume dg ha, radialCoeff,
    ENNReal.ofReal_mul (normalizedAbs_nonneg _), ENNReal.ofReal_mul (normalizedAbs_nonneg _)]
  have he : haarScale (eigenGap t) * haarScale (p^n) * haarScale a = 1 := by
    rw [← haarScale_mul, ← haarScale_mul, show eigenGap t * p^n * a = 1 by
      unfold a; have hn := pow_ne_zero n π.val.ne_zero; field_simp]
    simp [haarScale, normalizedAbs_one]
  change haarScale (eigenGap t) * (haarScale (p^n) * _) * (_ * haarScale a) ≤ _
  apply le_of_eq
  conv_rhs => rw [← one_mul (dg _ * _), ← he]
  ac_rfl

include ht hw in
theorem integral_orbitalMajorant_le {t : diagonal F} (hg : eigenGap t ≠ 0) :
    Integrable (π.orbitalMajorant t) dq ∧ (∫ q, π.orbitalMajorant t q ∂dq) ≤ orbitalBound dg := by
  let l (q : Q) := π.cartanLevel (splitConjugacy (t,q))
  let b (n : ℕ) := ENNReal.ofReal (normalizedAbs F (eigenGap t) * π.radialCoeff 2 n)
  have hl : Measurable l := π.measurable_cartanLevel.comp
    (measurable_splitConjugacy.comp (measurable_const.prodMk measurable_id))
  have hm : Measurable (π.orbitalMajorant t) :=
    measurable_const.mul ((measurable_of_countable (π.radialCoeff 2)).comp hl)
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)^2) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    exact h.congr fun i => by simp
  have hfin := ENNReal.mul_lt_top (isCompact_integral.measure_lt_top (μ := dg))
    hsum.tsum_ofReal_lt_top
  have he : (∫⁻ q, ENNReal.ofReal (π.orbitalMajorant t q) ∂dq) ≤
      dg (integral F) * ∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1)^2) := by
    change (∫⁻ q, b (l q) ∂dq) ≤ _
    rw [← lintegral_map (measurable_of_countable b) hl, lintegral_countable', ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    rw [Measure.map_apply hl (measurableSet_singleton n)]
    exact π.orbital_shell_le dg dt ht dq hw hg n
  constructor
  · refine ⟨hm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    simp only [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (π.orbitalMajorant_nonneg t _)]
    exact he.trans_lt hfin
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (π.orbitalMajorant_nonneg t))
      hm.aestronglyMeasurable]
    exact ENNReal.toReal_mono hfin.ne he

variable {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}

omit [MeasurableSpace G] [BorelSpace G] in
private theorem decay_cancel (x : G) (r : ℕ) :
    π.radialDecay (r+3) x * ((π.cartanLevel x : ℝ) + 1) ^ (r+1) = π.radialDecay 2 x := by
  simp only [radialDecay, radialCoeff, show r + 3 = (r + 1) + 2 from rfl, pow_add]
  field_simp

omit [MeasurableSpace G] [BorelSpace G] in
theorem norm_orbit_integrand_le (f : π.GroupSchwartz ζ) {w : Q → ℝ}
    (hb : ∀ q, |w q| ≤ 1 + π.scaledWidth q) {t : diagonal F} (hg : eigenGap t ≠ 0)
    (r : ℕ) (q : Q) :
    ‖f (splitConjugacy (t,q)) * (w q : ℂ)‖ ≤
      π.groupSeminorm (r+3) f * π.orbitalLoss t / (π.length t + 1)^r *
        π.radialDecay 2 (splitConjugacy (t,q)) := by
  let x := splitConjugacy (t,q)
  let n := (π.cartanLevel x : ℝ)
  have hL := π.length_nonneg t
  have hw := (hb q).trans (π.scaledWidth_le_loss hg q)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity : 0 < (π.length t + 1)^r)]
  calc
    _ ≤ (π.groupSeminorm (r+3) f * π.radialDecay (r+3) x) *
        (π.orbitalLoss t * (n + 1)) * (n + 1)^r :=
      mul_le_mul (mul_le_mul (π.norm_groupSchwartz_le f (r+3) x) hw (abs_nonneg _)
        (mul_nonneg (apply_nonneg _ _) (π.radialDecay_nonneg _ _)))
        (pow_le_pow_left₀ (by positivity) (add_le_add (π.length_le_cartanLevel t q) le_rfl) r)
        (by positivity) (mul_nonneg (mul_nonneg (apply_nonneg _ _) (π.radialDecay_nonneg _ _))
          ((abs_nonneg _).trans hw))
    _ = π.groupSeminorm (r+3) f * π.orbitalLoss t * π.radialDecay 2 x := by
      rw [← π.decay_cancel x r, pow_succ]
      unfold n
      ring

include ht hw in
/-- Absolute convergence on each regular split conjugacy class. -/
theorem integrable_orbit_integrand (f : π.GroupSchwartz ζ) {w : Q → ℝ}
    (hc : Continuous w) (hb : ∀ q, |w q| ≤ 1 + π.scaledWidth q)
    {t : diagonal F} (hg : eigenGap t ≠ 0) :
    Integrable (fun q => f (splitConjugacy (t,q)) * (w q : ℂ)) dq := by
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  have hm : Continuous (fun q => f (splitConjugacy (t,q)) * (w q : ℂ)) :=
    ((π.continuous_groupSchwartz f).comp
      (continuous_splitConjugacy.comp (continuous_const.prodMk continuous_id))).mul
        (Complex.continuous_ofReal.comp hc)
  have hi := (π.integral_orbitalMajorant_le dg dt ht dq hw hg).1
  have hi' : Integrable (fun q => π.radialDecay 2 (splitConjugacy (t,q))) dq := by
    simpa only [orbitalMajorant, ← mul_assoc, inv_mul_cancel₀ (normalizedAbs_pos hg).ne',
      one_mul] using hi.const_mul (normalizedAbs F (eigenGap t))⁻¹
  exact (hi'.const_mul _).mono' hm.aestronglyMeasurable
    (ae_of_all _ (π.norm_orbit_integrand_le f hb hg 0))

include ht hw in
/-- Rapid decrease in the torus height, with a single logarithmic loss on the compact
unit subgroup for weights of at most linear growth in the width. -/
theorem norm_singleOrbital_le (f : π.GroupSchwartz ζ) {w : Q → ℝ}
    (hb : ∀ q, |w q| ≤ 1 + π.scaledWidth q) (t : diagonal F) (r : ℕ) :
    ‖singleOrbital dq w f t‖ ≤
      π.groupSeminorm (r+3) f * π.orbitalLoss t / (π.length t + 1)^r * orbitalBound dg := by
  let C := π.groupSeminorm (r+3) f * π.orbitalLoss t / (π.length t + 1)^r
  have hc : 0 ≤ C := div_nonneg
    (mul_nonneg (apply_nonneg _ _) (zero_le_one.trans (π.one_le_orbitalLoss t)))
    (pow_nonneg (add_nonneg (π.length_nonneg t) zero_le_one) _)
  rw [singleOrbital, sqrt_discriminant]
  by_cases hg : eigenGap t = 0
  · rw [hg, show normalizedAbs F 0 = 0 by simp [normalizedAbs], Complex.ofReal_zero, zero_mul,
      norm_zero]
    exact mul_nonneg hc ENNReal.toReal_nonneg
  obtain ⟨hi, hm⟩ := π.integral_orbitalMajorant_le dg dt ht dq hw hg
  rw [← integral_const_mul]
  refine le_trans (norm_integral_le_of_norm_le (hi.const_mul C) (ae_of_all _ fun q => ?_)) ?_
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (normalizedAbs_nonneg _),
      orbitalMajorant, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (π.norm_orbit_integrand_le f hb hg r q)
      (normalizedAbs_nonneg _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hm hc

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
