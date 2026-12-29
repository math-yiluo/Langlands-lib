import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoCartanBounds
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoWidthVolume
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGapLog

/-! # Absolute convergence of the split Cartan ball density -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)
local notation "uT" => TruncationData.truncation (truncationData F)

/-- Diagonal elements in the group Cartan cutoff. -/
def diagonalCutoff (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F] (T : ℝ) :
    Set (diagonal F) := {γ | γ.val ∈ (truncationData F).truncationSet T}

theorem mem_diagonalCutoff {T : ℝ} {γ : diagonal F} {q : Q}
    (h : splitConjugacy (γ,q) ∈ (truncationData F).truncationSet T) : γ ∈ diagonalCutoff F T := by
  have hR := (mem_truncationSet_iff_radius _ _).mp h
  have ht : (splitConjugacy (γ,q)).val.trace = γ.val.val 0 0 + γ.val.val 1 1 := by
    change (q.out.val * γ.val.val * (q.out⁻¹).val).trace = _
    rw [Matrix.trace_mul_cycle]
    change (q.out⁻¹ * q.out * γ.val).val.trace = _
    simp [Matrix.trace, Fin.sum_univ_two]
  have hm : max ‖γ.val.val 0 0‖ ‖γ.val.val 1 1‖ ≤ Real.exp |T| := by
    by_cases he : ‖γ.val.val 0 0‖ = ‖γ.val.val 1 1‖
    · have e := γ.val.property
      rw [det_fin_two, γ.property.1, zero_mul, sub_zero] at e
      have h₁ := congrArg norm e
      rw [norm_mul, norm_one, he] at h₁
      rw [he, max_self]
      exact le_trans (by nlinarith : ‖γ.val.val 1 1‖ ≤ 1) (Real.one_le_exp (abs_nonneg T))
    · rw [← IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm he, ← ht]
      simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]
      have e := (cartanRadius_le_iff _ _).mp hR
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (e 0 0) (e 1 1))
  apply (mem_truncationSet_iff_radius T γ.val).mpr
  simpa only [cartanRadius, rowNorm, γ.property.1, γ.property.2, norm_zero,
    max_eq_left (norm_nonneg _), max_eq_right (norm_nonneg _)] using hm

theorem width_le_log_div {T : ℝ} {γ : diagonal F} {q : Q} {a : F} (ha : Real.exp |T| ≤ ‖a‖)
    (hg : eigenGap γ ≠ 0) (h : splitConjugacy (γ,q) ∈ (truncationData F).truncationSet T) :
    quotientWidth q ≤ Real.log ‖a / eigenGap γ‖ := by
  have h₁ := (mem_truncationSet_iff_radius _ _).mp h
  have h₂ := (mem_truncationSet_iff_radius _ γ.val).mp (mem_diagonalCutoff h)
  have hb := (gap_mul_exp_width_le γ q).trans (max_le h₁ ((cartanRadius_le_iff _ _).mp h₂ 1 1))
  rw [← Real.exp_le_exp, norm_div, Real.exp_log (div_pos ((Real.exp_pos _).trans_le ha)
    (norm_pos_iff.mpr hg)), le_div_iff₀ (norm_pos_iff.mpr hg), mul_comm]
  exact hb.trans ha

variable [LocallyCompactSpace F]

theorem isCompact_diagonalCutoff (T : ℝ) : IsCompact (diagonalCutoff F T) := by
  have h : IsClosed (diagonal F : Set G) :=
    (isClosed_eq (show Continuous (fun x : G => x.val 0 1) by fun_prop) continuous_const).inter
      (isClosed_eq (show Continuous (fun x : G => x.val 1 0) by fun_prop) continuous_const)
  exact h.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_truncationSet T)

omit [IsUltrametricDist F] in
theorem normalizedAbs_mul (x y : F) :
    normalizedAbs F (x*y) = normalizedAbs F x * normalizedAbs F y := by
  by_cases hx : x = 0
  · simp [hx, normalizedAbs]
  by_cases hy : y = 0
  · simp [hy, normalizedAbs]
  simp only [normalizedAbs, dite_eq_right (mul_ne_zero hx hy), dite_eq_right hx, dite_eq_right hy]
  rw [show Units.mk0 (x*y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy from Units.ext rfl,
    map_mul, NNReal.coe_mul]

omit [IsUltrametricDist F] in
theorem discriminant_cancel {γ : diagonal F} (hg : eigenGap γ ≠ 0) (a : F) :
    normalizedAbs F (discriminant F γ) * (normalizedAbs F (a / eigenGap γ)) ^ 2 =
    (normalizedAbs F a) ^ 2 := by
  have e := normalizedAbs_eq_of_norm_eq (norm_neg ((eigenGap γ)^2))
  rw [discriminant_eq_neg_gap_sq, e, sq, normalizedAbs_mul, ← sq, ← mul_pow,
    ← normalizedAbs_mul, mul_div_cancel₀ _ hg]

open Function in
private theorem integral_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} {s : Set X} {C : ℝ} (hm : Measurable f) (hs : MeasurableSet s)
    (hfin : μ s < ∞) (hz : support f ⊆ s) (hb : ∀ x ∈ s, ‖f x‖ ≤ C) :
    Integrable f μ ∧ ‖∫ x, ‖f x‖ ∂μ‖ ≤ C * μ.real s := by
  constructor
  · apply (integrableOn_iff_integrable_of_support_subset hz).mp
    exact Measure.integrableOn_of_bounded hfin.ne hm.aestronglyMeasurable ((ae_restrict_mem hs).mono hb)
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) (fun x hx =>
      norm_eq_zero.mpr (notMem_support.mp (mt (@hz x) hx)))]
    exact norm_setIntegral_le_of_norm_le_const hfin fun x hx => by simpa using hb x hx

private theorem of_splitBallDensity_ne_zero {γ : diagonal F} {p : Q × Q} {ℓ T : ℝ}
    (h : splitBallDensity ℓ T (γ,p) ≠ 0) : eigenGap γ ≠ 0 ∧
      splitConjugacy (γ,p.1) ∈ (truncationData F).truncationSet T ∧
      splitConjugacy (γ,p.2) ∈ (truncationData F).truncationSet T := by
  have h₁ := left_ne_zero_of_mul h
  refine ⟨fun he => ?_, ?_, ?_⟩
  · apply h₁
    simp [splitDensity, discriminant_eq_neg_gap_sq, he, normalizedAbs]
  · by_contra hn
    apply h₁
    simp [splitDensity, orbitalDensity, TruncationData.truncation_apply, splitConjugacy] at hn ⊢
    simp [hn]
  · by_contra hn
    apply h₁
    simp [splitDensity, orbitalDensity, TruncationData.truncation_apply, splitConjugacy] at hn ⊢
    simp [hn]

omit [LocallyCompactSpace F] [IsUltrametricDist F] in
/-- A positive bound for one plus the orbital volume weight on the split support. -/
def logGapFactor (ℓ : ℝ) (a : F) (γ : diagonal F) : ℝ :=
  1 + 2 * ℓ⁻¹ * |Real.log ‖a‖ - Real.log ‖eigenGap γ‖|

private theorem norm_splitBallDensity_le {ℓ T : ℝ} (hℓ : 0 < ℓ) {a : F}
    (ha : Real.exp |T| ≤ ‖a‖) (γ : diagonal F) (p : Q × Q) :
    ‖splitBallDensity ℓ T (γ,p)‖ ≤ normalizedAbs F (discriminant F γ) * logGapFactor ℓ a γ := by
  have hn := normalizedAbs_nonneg (discriminant F γ)
  by_cases h : splitBallDensity ℓ T (γ,p) = 0
  · rw [h, norm_zero]
    exact mul_nonneg hn (by unfold logGapFactor; positivity)
  obtain ⟨hg, hp, hq⟩ := of_splitBallDensity_ne_zero h
  have h₁ := width_le_log_div ha hg hp
  have h₂ := width_le_log_div ha hg hq
  have he : Real.log ‖a / eigenGap γ‖ = Real.log ‖a‖ - Real.log ‖eigenGap γ‖ := by
    rw [norm_div, Real.log_div ((Real.exp_pos _).trans_le ha).ne' (norm_pos_iff.mpr hg).ne']
  have hv : 0 ≤ orbitalWeight (volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume)) p :=
    ENNReal.toReal_nonneg
  have ho : orbitalDensity (uT T) (uT T) γ p = 1 := by
    change uT T (splitConjugacy (γ,p.1)) * conj (uT T (splitConjugacy (γ,p.2))) = 1
    simp [TruncationData.truncation_apply, hp, hq]
  simp only [splitBallDensity, splitDensity, ho, mul_one, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hn, abs_of_nonneg (add_nonneg zero_le_one hv)]
  apply mul_le_mul_of_nonneg_left _ hn
  rw [orbitalWeight, volumeWeight_smul_volume (inv_nonneg.mpr hℓ.le), logGapFactor, ← he]
  change 1 + ℓ⁻¹ * (quotientWidth p.1 + quotientWidth p.2) ≤ _
  have hb := add_le_add (h₁.trans (le_abs_self _)) (h₂.trans (le_abs_self _))
  linarith [mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hℓ.le)]

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]

local notation "dq" => sliceMeasure dg (diagonal F) (heightSlice F)

theorem measurable_splitBallDensity {ℓ : ℝ} (hℓ : 0 < ℓ) (T : ℝ) :
    Measurable (splitBallDensity (F := F) ℓ T) := by
  have h := (cartanBall_test (F := F) T).1.continuous
  unfold splitBallDensity
  simp only [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one]
  exact (measurable_splitDensity h h).add (measurable_splitDensity_mul h h hℓ)

set_option maxHeartbeats 600000 in
/-- Uniform bound after both orbital integrations. The discriminant factor
from the squared eigenvalue gap exactly cancels the growth of the two width volumes. -/
theorem splitBallDensity_bound {ℓ T : ℝ} (hℓ : 0 < ℓ) {a : F} (ha : Real.exp |T| ≤ ‖a‖)
    (γ : diagonal F) :
    Integrable (fun p => splitBallDensity ℓ T (γ,p)) ((dq).prod dq) ∧
    ‖∫ p, ‖splitBallDensity ℓ T (γ,p)‖ ∂(dq).prod dq‖ ≤
      (diagonalCutoff F T).indicator (fun t =>
        (dg.real (integral F) * normalizedAbs F a)^2 * logGapFactor ℓ a t) γ := by
  have := sigmaFinite_sliceMeasure dg
  by_cases h : ∀ p, splitBallDensity ℓ T (γ,p) = 0
  · simp only [h, norm_zero, integral_zero]
    refine ⟨integrable_zero _ _ _, ?_⟩
    apply Set.indicator_nonneg
    intro t _
    unfold logGapFactor
    positivity
  push Not at h
  obtain ⟨p, hp⟩ := h
  obtain ⟨hg, h₁, _⟩ := of_splitBallDensity_ne_zero hp
  rw [Set.indicator_of_mem (mem_diagonalCutoff h₁)]
  let B := {q : Q | quotientWidth q ≤ Real.log ‖a / eigenGap γ‖}
  have hr := (quotientWidth_nonneg p.1).trans (width_le_log_div ha hg h₁)
  have hab := (Real.log_nonneg_iff (show 0 < ‖a / eigenGap γ‖ by
    rw [norm_div]; exact div_pos ((Real.exp_pos _).trans_le ha) (norm_pos_iff.mpr hg))).mp hr
  have hm : MeasurableSet B := measurableSet_quotientWidth_le _
  have hfin : dq B < ∞ := (sliceMeasure_quotientWidth dg hr).2
  have hf : ((dq).prod dq) (B ×ˢ B) < ∞ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top hfin hfin
  have hs : Function.support (fun q => splitBallDensity ℓ T (γ,q)) ⊆ B ×ˢ B := by
    intro q hq
    obtain ⟨_, hs₁, hs₂⟩ := of_splitBallDensity_ne_zero hq
    exact ⟨width_le_log_div ha hg hs₁, width_le_log_div ha hg hs₂⟩
  have hmeas : Measurable (fun q => splitBallDensity ℓ T (γ,q)) :=
    (measurable_splitBallDensity hℓ T).comp (measurable_const.prodMk measurable_id)
  obtain ⟨hi, hb⟩ := integral_bound hmeas (hm.prod hm) hf hs
    (fun q _ => norm_splitBallDensity_le hℓ ha γ q)
  refine ⟨hi, hb.trans (le_of_eq ?_)⟩
  have e : (dq).real B = dg.real (integral F) * normalizedAbs F (a / eigenGap γ) := by
    rw [measureReal_def, show dq B = _ from sliceMeasure_width_volume dg hab, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (normalizedAbs_nonneg _)]
    rfl
  rw [measureReal_prod_prod, e, mul_pow, ← discriminant_cancel hg a]
  ring

/-- Absolute convergence with both cutoff tests and the sum of the two split weights. -/
theorem integrable_splitBallDensity (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
    (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) {ℓ : ℝ} (hℓ : 0 < ℓ) (T : ℝ) :
    Integrable (splitBallDensity ℓ T) (dt.prod ((dq).prod dq)) := by
  have := sigmaFinite_sliceMeasure dg
  have : LocallyCompactSpace (diagonal F) :=
    (diagonalEquiv (F := F)).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have hm := measurable_splitBallDensity (F := F) hℓ T
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm F (Real.exp |T|)
  have hb := splitBallDensity_bound dg hℓ ha.le
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun γ => (hb γ).1, ?_⟩
  have hk := isCompact_diagonalCutoff (F := F) T
  have hi := integrableOn_log_eigenGap dt ht hk
  have hc (r : ℝ) : IntegrableOn (fun _ => r) (diagonalCutoff F T) dt :=
    integrableOn_const hk.measure_lt_top.ne
  have hmajor : IntegrableOn (logGapFactor ℓ a) (diagonalCutoff F T) dt :=
    (hc 1).add (((hc (Real.log ‖a‖)).sub hi).abs.const_mul (2 * ℓ⁻¹))
  have hm' : IntegrableOn (fun t => (dg.real (integral F) * normalizedAbs F a)^2 * logGapFactor ℓ a t)
      (diagonalCutoff F T) dt := hmajor.const_mul _
  apply ((integrable_indicator_iff hk.measurableSet).mpr hm').mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  exact ae_of_all _ fun γ => (hb γ).2

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
