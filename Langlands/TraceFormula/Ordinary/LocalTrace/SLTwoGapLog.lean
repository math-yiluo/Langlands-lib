import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoRegularSupport

/-! # Local integrability of the logarithm of the eigenvalue gap -/

noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F]

/-- Closed ball in the first diagonal entry, at a geometric sequence of radii. -/
def diagonalBall (c b : F) (n : ℕ) : Set (diagonal F) :=
  {γ | ‖γ.val.val 0 0 - c‖ ≤ ‖b‖ ^ (n + 1)}

theorem isClosed_diagonalBall (c b : F) (n : ℕ) : IsClosed (diagonalBall c b n) :=
  isClosed_le (by fun_prop) continuous_const

variable [IsUltrametricDist F] {c b : F} (hc : ‖c‖ = 1) (hb : 0 < ‖b‖) (hb' : ‖b‖ < 1)

include hc hb' in
theorem norm_entry_of_mem_diagonalBall {n : ℕ} {γ : diagonal F} (h : γ ∈ diagonalBall c b n) :
    ‖γ.val.val 0 0‖ = 1 := by
  have e : ‖γ.val.val 0 0 - c‖ < 1 :=
    lt_of_le_of_lt h (pow_lt_one₀ (norm_nonneg _) hb' (Nat.succ_ne_zero n))
  rw [← sub_add_cancel (γ.val.val 0 0) c, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
    (e.ne.trans_eq hc.symm), hc, max_eq_right e.le]

include hc hb hb' in
/-- A multiplicative translate of each smaller ball fits in its surrounding annulus. -/
theorem exists_diagonalBall_translate (n : ℕ) :
    ∃ a : diagonal F, ∀ γ ∈ diagonalBall c b (n+1),
      a * γ ∈ diagonalBall c b n \ diagonalBall c b (n+1) := by
  have hlt : ‖b ^ (n+1)‖ < ‖(1 : F)‖ := by
    rw [norm_pow, norm_one]
    exact pow_lt_one₀ hb.le hb' (Nat.succ_ne_zero n)
  have ha : 1 + b ^ (n+1) ≠ 0 := by
    rw [← norm_ne_zero_iff, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne',
      max_eq_left hlt.le, norm_one]
    exact one_ne_zero
  refine ⟨diagUnit (Units.mk0 _ ha), fun γ hγ => ?_⟩
  have lt : ‖b‖ ^ (n + 1 + 1) < ‖b‖ ^ (n+1) := by
    rw [pow_succ _ (n+1)]
    exact mul_lt_of_lt_one_right (pow_pos hb _) hb'
  have hu := norm_entry_of_mem_diagonalBall hc hb' hγ
  have e : ‖((diagUnit (Units.mk0 _ ha) * γ).val.val 0 0) - c‖ = ‖b‖ ^ (n+1) := by
    have he : (diagUnit (Units.mk0 _ ha) * γ).val.val 0 0 - c =
        (γ.val.val 0 0 - c) + b ^ (n+1) * γ.val.val 0 0 := by
      change ((diagUnit (Units.mk0 _ ha)).val.val * γ.val.val) 0 0 - c = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, diagUnit]
      ring
    have hn : ‖γ.val.val 0 0 - c‖ < ‖b ^ (n+1) * γ.val.val 0 0‖ := by
      rw [norm_mul, norm_pow, hu, mul_one]
      exact lt_of_le_of_lt hγ lt
    rw [he, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hn.ne, max_eq_right hn.le,
      norm_mul, norm_pow, hu, mul_one]
  exact ⟨e.le, not_le.mpr (lt.trans_eq e.symm)⟩

variable [MeasurableSpace (diagonal F)] [BorelSpace (diagonal F)]
  (dt : Measure (diagonal F)) [dt.IsMulLeftInvariant]
  (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)

include hc hb' ht in
omit [BorelSpace (diagonal F)] [dt.IsMulLeftInvariant] in
theorem measure_diagonalBall_le (n : ℕ) : dt (diagonalBall c b n) ≤ 1 :=
  (measure_mono (fun _ h => norm_entry_of_mem_diagonalBall hc hb' h)).trans ht.le

include hc hb hb' ht in
theorem measureReal_diagonalBall_le (n : ℕ) : dt.real (diagonalBall c b n) ≤ (1/2 : ℝ) ^ n := by
  have hf (m : ℕ) : dt (diagonalBall c b m) ≠ ∞ :=
    (lt_of_le_of_lt (measure_diagonalBall_le hc hb' dt ht m) ENNReal.one_lt_top).ne
  induction n with
  | zero =>
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top
      (measure_diagonalBall_le hc hb' dt ht 0)
  | succ n ih =>
    obtain ⟨a, ha⟩ := exists_diagonalBall_translate hc hb hb' n
    have hsub : diagonalBall c b (n+1) ⊆ diagonalBall c b n := fun _ h =>
      le_trans h (pow_le_pow_of_le_one hb.le hb'.le (Nat.le_succ _))
    have e := measureReal_add_sdiff (isClosed_diagonalBall c b (n+1)).measurableSet (hf (n+1)) (hf n)
    rw [Set.union_eq_self_of_subset_left hsub] at e
    have hlt : dt.real (diagonalBall c b (n+1)) ≤ dt.real (diagonalBall c b n \ diagonalBall c b (n+1)) := by
      unfold Measure.real
      apply ENNReal.toReal_mono (measure_ne_top_of_subset Set.sdiff_subset (hf n))
      rw [← measure_preimage_mul dt a (diagonalBall c b n \ diagonalBall c b (n+1))]
      exact measure_mono ha
    rw [pow_succ]
    linarith

include hc hb hb' ht in
private theorem integrableOn_log_diagonalBall :
    IntegrableOn (fun γ : diagonal F => Real.log ‖γ.val.val 0 0 - c‖) (diagonalBall c b 0) dt := by
  let d := fun γ : diagonal F => ‖γ.val.val 0 0 - c‖
  have hd : Continuous d := by unfold d; fun_prop
  let s := fun n : ℕ => diagonalBall c b n ∩ {γ | ‖b‖ ^ (n+1+1) ≤ d γ}
  let f := fun γ => Real.log (d γ)
  have hs (n : ℕ) : MeasurableSet (s n) :=
    ((isClosed_diagonalBall _ _ _).inter (isClosed_le continuous_const hd)).measurableSet
  have hf (n : ℕ) : dt (diagonalBall c b n) < ∞ :=
    lt_of_le_of_lt (measure_diagonalBall_le hc hb' dt ht n) ENNReal.one_lt_top
  have hsf (n : ℕ) : dt (s n) < ∞ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) (hf n)
  have hbound (n : ℕ) (γ : diagonal F) (hγ : γ ∈ s n) :
      ‖f γ‖ ≤ ((n : ℝ) + 2) * (-Real.log ‖b‖) := by
    have h₁ : d γ ≤ ‖b‖ ^ (n+1) := hγ.1
    have h₂ : ‖b‖ ^ (n+1+1) ≤ d γ := hγ.2
    have h₃ := Real.log_le_log (pow_pos hb _) h₂
    rw [Real.log_pow] at h₃
    have h₄ := Real.log_nonpos ((pow_pos hb _).le.trans h₂)
      (h₁.trans (pow_le_one₀ hb.le hb'.le))
    rw [Real.norm_eq_abs, abs_of_nonpos (show f γ ≤ 0 from h₄)]
    unfold f
    push_cast at h₃
    linarith
  have hi (n : ℕ) : IntegrableOn f (s n) dt := by
    apply Measure.integrableOn_of_bounded (hsf n).ne hd.measurable.log.aestronglyMeasurable
    exact (ae_restrict_mem (hs n)).mono (hbound n)
  have ht' : Summable (fun n : ℕ => ((n : ℝ) + 2) * (-Real.log ‖b‖) * (1/2 : ℝ) ^ n) := by
    have half : ‖(1/2 : ℝ)‖ < 1 := by norm_num
    have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 half
    have h₂ := (summable_geometric_of_norm_lt_one half).mul_left (2 : ℝ)
    apply ((h₁.add h₂).mul_left (-Real.log ‖b‖)).congr
    intro n
    simp only [pow_one]
    ring
  have hi' : IntegrableOn f (⋃ n, s n) dt := by
    apply integrableOn_iUnion_of_summable_integral_norm hi
    apply Summable.of_norm_bounded ht'
    intro n
    refine (norm_setIntegral_le_of_norm_le_const (C := ((n : ℝ) + 2) * (-Real.log ‖b‖))
      (hsf n) (fun γ hγ => ?_)).trans ?_
    · simpa only [norm_norm] using hbound n γ hγ
    · exact mul_le_mul_of_nonneg_left ((measureReal_mono Set.inter_subset_left (hf n).ne).trans
        (measureReal_diagonalBall_le hc hb hb' dt ht n))
        (mul_nonneg (by positivity) (neg_nonneg.mpr (Real.log_nonpos hb.le hb'.le)))
  have hz : IntegrableOn f {γ | d γ = 0} dt :=
    integrableOn_zero.congr_fun (fun γ hγ => by simp [f, show d γ = 0 from hγ])
      (isClosed_eq hd continuous_const).measurableSet
  apply (hz.union hi').mono_set
  intro γ hγ
  by_cases he : d γ = 0
  · exact Or.inl he
  right
  have hp : 0 < d γ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
  have hle : d γ ≤ ‖b‖ := by simpa only [zero_add, pow_one] using
    (show d γ ≤ ‖b‖ ^ (0+1) from hγ)
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near_of_lt_one hp (hle.trans hb'.le) hb hb'
  cases n with
  | zero => simp only [zero_add, pow_one] at hn; exact False.elim (not_lt.mpr hle hn)
  | succ m => exact Set.mem_iUnion.mpr ⟨m, hn', hn.le⟩

variable [LocallyCompactSpace F] [IsLocallyFiniteMeasure dt]

include hc ht in
/-- A logarithmic singularity at a prescribed unit is locally integrable. -/
theorem integrableOn_log_diagonal {A : Set (diagonal F)} (hA : IsCompact A) :
    IntegrableOn (fun γ : diagonal F => Real.log ‖γ.val.val 0 0 - c‖) A dt := by
  obtain ⟨π⟩ := nonempty_uniformizer F
  let a := (π.val : F)
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr π.val.ne_zero
  have hi := integrableOn_log_diagonalBall hc ha π.lt_one dt ht
  have hd : Continuous (fun γ : diagonal F => ‖γ.val.val 0 0 - c‖) := by fun_prop
  have hk := hA.inter_right (isClosed_le (continuous_const (y := ‖a‖)) hd)
  have hc' := hd.continuousOn.log (s := A ∩ {γ | ‖a‖ ≤ ‖γ.val.val 0 0 - c‖})
    (fun _ hγ => (lt_of_lt_of_le ha hγ.2).ne')
  apply ((hc'.integrableOn_compact hk).union hi).mono_set
  intro γ hγ
  rcases le_total ‖a‖ ‖γ.val.val 0 0 - c‖ with h | h
  · exact Or.inl ⟨hγ, h⟩
  · right
    change ‖γ.val.val 0 0 - c‖ ≤ ‖a‖ ^ (0 + 1)
    simpa using h

include ht in
/-- The logarithm of the eigenvalue gap is integrable on compact subsets of the torus. -/
theorem integrableOn_log_eigenGap {A : Set (diagonal F)} (hA : IsCompact A) :
    IntegrableOn (fun γ => Real.log ‖eigenGap γ‖) A dt := by
  have h₁ := integrableOn_log_diagonal (c := (1 : F)) norm_one dt ht hA
  have h₂ := integrableOn_log_diagonal (c := (-1 : F)) (by simp) dt ht hA
  have h₃ := (continuous_height (F := F)).continuousOn.integrableOn_compact (μ := dt) hA
  have hd : Continuous (fun γ : diagonal F => ‖eigenGap γ‖) := by unfold eigenGap; fun_prop
  apply ((h₁.add h₂).sub h₃).norm.mono' hd.measurable.log.aestronglyMeasurable
  apply ae_of_all
  intro γ
  by_cases h : eigenGap γ = 0
  · simp only [h, norm_zero, Real.log_zero, norm_nonneg]
  have ha : γ.val.val 0 0 ≠ 0 := (diagonalEquiv.symm γ).ne_zero
  have e : eigenGap γ * γ.val.val 0 0 = (γ.val.val 0 0 - 1) * (γ.val.val 0 0 - -1) := by
    have hdet := γ.val.property
    rw [det_fin_two, γ.property.1, zero_mul, sub_zero] at hdet
    unfold eigenGap
    linear_combination -hdet
  have hp : (γ.val.val 0 0 - 1) * (γ.val.val 0 0 - -1) ≠ 0 := e ▸ mul_ne_zero h ha
  have he := congrArg (fun t : F => Real.log ‖t‖) e
  simp only [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr h) (norm_ne_zero_iff.mpr ha),
    Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul hp))
      (norm_ne_zero_iff.mpr (right_ne_zero_of_mul hp))] at he
  rw [eq_sub_iff_add_eq.mpr he]
  exact le_rfl

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
