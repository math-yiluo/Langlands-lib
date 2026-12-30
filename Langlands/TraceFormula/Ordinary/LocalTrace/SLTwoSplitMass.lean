import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoWeylMeasure
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoCartanIntersection

/-! # The split measure for simultaneous absolute bounds -/

noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)
local notation "D" => diagonal F × Q × Q
local notation "v" ℓ => orbitalWeight (volumeWeight F (ENNReal.ofReal (ℓ : ℝ)⁻¹ • volume))

/-- Absolute discriminant multiplied by one plus the orbital volume weight. -/
def splitWeight (ℓ : ℝ) (z : D) : ℝ≥0∞ :=
  haarScale (discriminant F z.1) * ENNReal.ofReal (1 + (v ℓ) z.2)

omit [IsUltrametricDist F] in
theorem splitWeight_ne_top (ℓ : ℝ) (z : D) : splitWeight ℓ z ≠ ∞ :=
  ENNReal.mul_ne_top (haarScale_ne_top _) ENNReal.ofReal_ne_top

/-- The negative part of the logarithm of the eigenvalue gap. -/
def gapPenalty (γ : diagonal F) : ℝ≥0∞ := ENNReal.ofReal (-Real.log ‖eigenGap γ‖)

omit [LocallyCompactSpace F] in
private theorem gapPenalty_zero {γ : diagonal F} (h : ‖γ.val.val 0 0‖ ≠ 1) : gapPenalty γ = 0 := by
  have he : γ.val.val 1 1 = (γ.val.val 0 0)⁻¹ :=
    eq_inv_of_mul_eq_one_left (diagonalEquiv.symm γ).inv_val
  have ha : 0 < ‖γ.val.val 0 0‖ := norm_pos_iff.mpr (diagonalEquiv.symm γ).ne_zero
  have hn : ‖γ.val.val 0 0‖ ≠ ‖-γ.val.val 1 1‖ := by
    rw [norm_neg, he, norm_inv]
    rcases h.lt_or_gt with h'|h'
    · exact (h'.trans (one_lt_inv_iff₀.mpr ⟨ha,h'⟩)).ne
    · exact ((inv_lt_one_of_one_lt₀ h').trans h').ne'
  apply ENNReal.ofReal_eq_zero.mpr
  apply neg_nonpos.mpr
  apply Real.log_nonneg
  rw [eigenGap, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hn,
    norm_neg, he, norm_inv]
  exact le_max_iff.mpr (h.lt_or_gt.elim (fun h' => Or.inr (one_lt_inv_iff₀.mpr ⟨ha,h'⟩).le)
    (fun h' => Or.inl h'.le))

omit [IsUltrametricDist F] in
private theorem cancel_two_gaps {γ : diagonal F} (hg : eigenGap γ ≠ 0) (a b : F) :
    haarScale (discriminant F γ) * (haarScale (a / eigenGap γ) * haarScale (b / eigenGap γ)) =
      haarScale a * haarScale b := by
  rw [discriminant_eq_neg_gap_sq, haarScale_neg, ← haarScale_mul, ← haarScale_mul, ← haarScale_mul]
  congr 1
  field_simp

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]

theorem measurable_splitWeight {ℓ : ℝ} (hℓ : 0 < ℓ) : Measurable (splitWeight (F := F) ℓ) := by
  have := secondCountable_group (F := F)
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  have hm : Measurable (fun z : D => (z.1,z.2.1)) := measurable_fst.prodMk measurable_snd.fst
  have hd := (measurable_discriminantScale (F := F)).comp hm
  have hv : Measurable (fun z : D => (v ℓ) z.2) :=
    (continuous_orbitalVolume (F := F) hℓ).measurable.comp measurable_snd
  exact hd.mul ((measurable_const (a := (1 : ℝ))).add hv).ennreal_ofReal

/-- A single measure controlling the absolute split terms with and without orbital weight. -/
def splitMass (dt : Measure (diagonal F)) (dq : Measure Q) (ℓ : ℝ) : Measure D :=
  (dt.prod (dq.prod dq)).withDensity (splitWeight ℓ)

theorem lintegral_gapPenalty_lt_top (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
    (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) : (∫⁻ t, gapPenalty t ∂dt) < ∞ := by
  have : LocallyCompactSpace (diagonal F) :=
    (diagonalEquiv (F := F)).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have hk := isCompact_diagonalCutoff (F := F) 0
  have h := integrableOn_log_eigenGap dt ht hk
  apply lt_of_le_of_lt _ h.neg.hasFiniteIntegral
  rw [← lintegral_indicator hk.measurableSet]
  apply lintegral_mono
  intro γ
  by_cases hγ : ‖γ.val.val 0 0‖ = 1
  · have hm : γ ∈ diagonalCutoff F 0 := by
      apply (mem_truncationSet_iff_radius _ _).mpr
      rw [cartanRadius_diagonal, height, hγ, Real.log_one]
    rw [Set.indicator_of_mem hm]
    change ENNReal.ofReal (-Real.log ‖eigenGap γ‖) ≤ ‖-Real.log ‖eigenGap γ‖‖ₑ
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  · rw [gapPenalty_zero hγ]
    exact bot_le

namespace Uniformizer

variable (π : Uniformizer F)
local notation "p" => (π.val : F)

/-- Two independent Cartan restrictions on the split orbital parameters. -/
def splitPairs (n m : ℕ) : Set D :=
  {z | splitConjugacy (z.1,z.2.1) ∈ π.cartanBall n ∧ splitConjugacy (z.1,z.2.2) ∈ π.cartanBall m}

theorem measurableSet_splitPairs (n m : ℕ) : MeasurableSet (π.splitPairs n m) :=
  ((π.isCompact_cartanBall n).measurableSet.preimage
    (measurable_splitConjugacy.comp (measurable_fst.prodMk measurable_snd.fst))).inter
    ((π.isCompact_cartanBall m).measurableSet.preimage
      (measurable_splitConjugacy.comp (measurable_fst.prodMk measurable_snd.snd)))

omit [IsUltrametricDist F] [LocallyCompactSpace F] [MeasurableSpace G] [BorelSpace G] in
private theorem exp_cut (n : ℕ) : Real.exp |(n : ℝ) * π.step| = ‖(p^n)⁻¹‖ := by
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) π.step_pos.le), step, mul_neg, Real.exp_neg,
    ← Real.log_pow, Real.exp_log (pow_pos (norm_pos_iff.mpr π.val.ne_zero) _), norm_inv, norm_pow]

omit [LocallyCompactSpace F] [MeasurableSpace G] [BorelSpace G] in
private theorem width_bound {γ : diagonal F} (hg : eigenGap γ ≠ 0) {q : Q} {n : ℕ}
    (h : splitConjugacy (γ,q) ∈ π.cartanBall n) :
    quotientWidth q ≤ Real.log ‖(p^n)⁻¹ / eigenGap γ‖ := width_le_log_div (π.exp_cut n).le hg h

omit [IsUltrametricDist F] [LocallyCompactSpace F] [MeasurableSpace G] [BorelSpace G] in
private theorem log_cut {γ : diagonal F} (hg : eigenGap γ ≠ 0) (n : ℕ) :
    Real.log ‖(p^n)⁻¹ / eigenGap γ‖ = n * π.step - Real.log ‖eigenGap γ‖ := by
  rw [norm_div, Real.log_div (norm_ne_zero_iff.mpr (inv_ne_zero (pow_ne_zero _ π.val.ne_zero)))
    (norm_ne_zero_iff.mpr hg), norm_inv, norm_pow, Real.log_inv, Real.log_pow, step, mul_neg]

private def weightBound (ℓ : ℝ) (n m : ℕ) (γ : diagonal F) : ℝ≥0∞ :=
  (diagonalCutoff F (n * π.step)).indicator
    (fun _ => ENNReal.ofReal (1 + ℓ⁻¹ * (((n : ℝ) + m) * π.step))) γ +
  ENNReal.ofReal (2 * ℓ⁻¹) * gapPenalty γ

omit [MeasurableSpace G] [BorelSpace G] in
private theorem weight_le {ℓ : ℝ} (hℓ : 0 < ℓ) {n m : ℕ} {γ : diagonal F} (hg : eigenGap γ ≠ 0)
    {u : Q × Q} (hu : (γ,u) ∈ π.splitPairs n m) :
    splitWeight ℓ (γ,u) ≤ haarScale (discriminant F γ) * π.weightBound ℓ n m γ := by
  have h₁ := π.width_bound hg hu.1
  have h₂ := π.width_bound hg hu.2
  rw [π.log_cut hg] at h₁ h₂
  apply mul_le_mul_right
  rw [weightBound, Set.indicator_of_mem (mem_diagonalCutoff hu.1), gapPenalty,
    ← ENNReal.ofReal_mul (by positivity)]
  apply le_trans _ ENNReal.ofReal_add_le
  apply ENNReal.ofReal_le_ofReal
  rw [orbitalWeight, volumeWeight_smul_volume (inv_nonneg.mpr hℓ.le)]
  change 1 + ℓ⁻¹ * (quotientWidth u.1 + quotientWidth u.2) ≤ _
  linarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (inv_nonneg.mpr hℓ.le)]

variable (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
local notation "dq" => sliceMeasure dg (diagonal F) (heightSlice F)

private theorem quotient_mass {γ : diagonal F} (hg : eigenGap γ ≠ 0) {q : Q} {n : ℕ}
    (h : splitConjugacy (γ,q) ∈ π.cartanBall n) :
    dq {u : Q | quotientWidth u ≤ Real.log ‖(p^n)⁻¹ / eigenGap γ‖} =
      dg (integral F) * haarScale ((p^n)⁻¹ / eigenGap γ) := by
  have hr := (quotientWidth_nonneg q).trans (π.width_bound hg h)
  have hp := norm_pos_iff.mpr (div_ne_zero (inv_ne_zero (pow_ne_zero n π.val.ne_zero)) hg)
  exact sliceMeasure_width_volume dg ((Real.log_nonneg_iff hp).mp hr)

private theorem section_bound {ℓ : ℝ} (hℓ : 0 < ℓ) (n m : ℕ) (γ : diagonal F) :
    (∫⁻ u, (π.splitPairs n m).indicator (splitWeight ℓ) (γ,u) ∂(dq).prod dq) ≤
      π.weightBound ℓ n m γ * (dg (integral F) ^ 2 * (haarScale (p^n)⁻¹ * haarScale (p^m)⁻¹)) := by
  have := sigmaFinite_sliceMeasure dg
  by_cases hg : eigenGap γ = 0
  · have hz (u : Q × Q) : (π.splitPairs n m).indicator (splitWeight ℓ) (γ,u) = 0 := by
      by_cases hu : (γ,u) ∈ π.splitPairs n m
      · simp [Set.indicator_of_mem hu, splitWeight, discriminant_eq_neg_gap_sq, hg]
      · exact Set.indicator_of_notMem hu _
    simp [hz]
  by_cases he : ∃ w : Q × Q, (γ,w) ∈ π.splitPairs n m
  swap
  · push Not at he
    simp [Set.indicator_of_notMem (he _)]
  obtain ⟨w,hw⟩ := he
  let B (i : ℕ) := {u : Q | quotientWidth u ≤ Real.log ‖(p^i)⁻¹ / eigenGap γ‖}
  have hb (i : ℕ) : MeasurableSet (B i) := measurableSet_quotientWidth_le _
  let c := haarScale (discriminant F γ) * π.weightBound ℓ n m γ
  calc
    _ ≤ ∫⁻ u, (B n ×ˢ B m).indicator (fun _ => c) u ∂(dq).prod dq := by
      apply lintegral_mono
      intro u
      by_cases hu : (γ,u) ∈ π.splitPairs n m
      · have hmem : u ∈ B n ×ˢ B m := ⟨π.width_bound hg hu.1, π.width_bound hg hu.2⟩
        simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hmem]
        exact π.weight_le hℓ hg hu
      · simp [Set.indicator_of_notMem hu]
    _ = _ := by
      rw [lintegral_indicator ((hb n).prod (hb m)), setLIntegral_const, Measure.prod_prod,
        show dq (B n) = _ from π.quotient_mass dg hg hw.1,
        show dq (B m) = _ from π.quotient_mass dg hg hw.2, ← cancel_two_gaps hg, sq]
      unfold c
      ac_rfl

variable (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
  (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)

include ht in
omit [LocallyCompactSpace F] in
theorem measure_diagonalCutoff (n : ℕ) :
    dt (diagonalCutoff F (n * π.step)) = 2 * (n : ℝ≥0∞) + 1 := by
  have he : diagonalCutoff F (n * π.step) =
      {t | ((-(n : ℤ) : ℤ) : ℝ) * π.step ≤ height F t ∧ height F t ≤ ((n : ℤ) : ℝ) * π.step} := by
    ext γ
    change γ.val ∈ (SLTwo.truncationData F).truncationSet _ ↔ _
    rw [mem_truncationSet_iff_radius, cartanRadius_diagonal, Real.exp_le_exp,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) π.step_pos.le), abs_le]
    simp only [Set.mem_ofPred_eq, Int.cast_neg, Int.cast_natCast, neg_mul]
  have hcard : (Finset.Icc (-(n : ℤ)) n).card = 2*n+1 := by rw [Int.card_Icc]; omega
  rw [he, measure_height_segment dt ht π.step_pos π.generates, hcard]
  push_cast
  rfl

include ht in
private theorem weightBound_integral {ℓ : ℝ} (hℓ : 0 < ℓ) (n m : ℕ) :
    (∫⁻ t, π.weightBound ℓ n m t ∂dt) ≤
      (2 * (1 + ENNReal.ofReal (ℓ⁻¹ * π.step)) +
        ENNReal.ofReal (2 * ℓ⁻¹) * ∫⁻ t, gapPenalty t ∂dt) * ((n+m+1 : ℕ) : ℝ≥0∞)^2 := by
  have hs := (isCompact_diagonalCutoff (F := F) (n * π.step)).measurableSet
  unfold weightBound
  rw [lintegral_add_left (measurable_const.indicator hs), lintegral_indicator hs, setLIntegral_const,
    π.measure_diagonalCutoff dt ht, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  conv_rhs => rw [add_mul]
  apply add_le_add
  · rw [sq]
    have h₁ : ENNReal.ofReal (1 + ℓ⁻¹ * (((n : ℝ) + m) * π.step)) ≤
        (1 + ENNReal.ofReal (ℓ⁻¹ * π.step)) * ((n+m+1 : ℕ) : ℝ≥0∞) := by
      have hp := π.step_pos
      rw [show ℓ⁻¹ * (((n : ℝ) + m) * π.step) = ℓ⁻¹ * π.step * (n+m) by ring,
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, add_mul, one_mul]
      push_cast
      exact add_le_add (le_add_self) (mul_le_mul_right le_self_add _)
    have h₂ : 2 * (n : ℝ≥0∞) + 1 ≤ 2 * ((n+m+1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 2*n+1 ≤ 2*(n+m+1) by omega)
    exact (mul_le_mul' h₁ h₂).trans_eq (by ac_rfl)
  · apply le_mul_of_one_le_right'
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ n+m+1 by omega))

include ht in
/-- For the split measure including the two weights, the loss after removing the
two field scales is at most quadratic. -/
theorem splitMass_bound {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n m : ℕ, splitMass dt dq ℓ (π.splitPairs n m) ≤
      C * ((n+m+1 : ℕ) : ℝ≥0∞)^2 * haarScale (p^n)⁻¹ * haarScale (p^m)⁻¹ := by
  have := locallyCompact_group (F := F)
  have := sigmaFinite_sliceMeasure dg
  let A := 2 * (1 + ENNReal.ofReal (ℓ⁻¹ * π.step)) +
    ENNReal.ofReal (2 * ℓ⁻¹) * ∫⁻ t, gapPenalty t ∂dt
  have ha : A ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lintegral_gapPenalty_lt_top dt ht).ne⟩
  refine ⟨A * dg (integral F) ^ 2, ENNReal.mul_ne_top ha
    (ENNReal.pow_ne_top isCompact_integral.measure_lt_top.ne), fun n m => ?_⟩
  have hs := π.measurableSet_splitPairs n m
  rw [splitMass, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ ((measurable_splitWeight hℓ).indicator hs).aemeasurable]
  apply le_trans (lintegral_mono (π.section_bound dg hℓ n m))
  rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top isCompact_integral.measure_lt_top.ne)
    (ENNReal.mul_ne_top (haarScale_ne_top _) (haarScale_ne_top _)))]
  exact (mul_le_mul_left (π.weightBound_integral dt ht hℓ n m) _).trans_eq (by unfold A; ac_rfl)

end Uniformizer

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
