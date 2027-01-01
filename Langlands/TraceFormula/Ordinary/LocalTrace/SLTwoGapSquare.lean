import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoOrbitalDecay

/-! # Local square integrability of the eigenvalue gap logarithm on the split torus -/

noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F]

variable [IsUltrametricDist F] {c b : F} (hc : ‖c‖ = 1) (hb : 0 < ‖b‖) (hb' : ‖b‖ < 1)

variable [MeasurableSpace (diagonal F)] [BorelSpace (diagonal F)]
  (dt : Measure (diagonal F)) [dt.IsMulLeftInvariant]
  (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)

include hc hb hb' ht in
private theorem integrableOn_log_sq_diagonalBall :
    IntegrableOn (fun γ : diagonal F => (Real.log ‖γ.val.val 0 0 - c‖)^2) (diagonalBall c b 0) dt := by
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
  let g := fun γ => (f γ)^2
  have hg (n : ℕ) (γ : diagonal F) (hγ : γ ∈ s n) :
      ‖g γ‖ ≤ (((n : ℝ) + 2) * (-Real.log ‖b‖))^2 := by
    rw [show g γ = (f γ)^2 from rfl, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound n γ hγ) _
  have hi (n : ℕ) : IntegrableOn g (s n) dt := by
    apply Measure.integrableOn_of_bounded (hsf n).ne (hd.measurable.log.pow_const 2).aestronglyMeasurable
    exact (ae_restrict_mem (hs n)).mono (hg n)
  have ht' : Summable (fun n : ℕ => (((n : ℝ) + 2) * (-Real.log ‖b‖))^2 * (1/2 : ℝ) ^ n) := by
    have half : ‖(1/2 : ℝ)‖ < 1 := by norm_num
    have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2 half
    have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 half).mul_left (4 : ℝ)
    have h₀ := (summable_geometric_of_norm_lt_one half).mul_left (4 : ℝ)
    apply (((h₂.add h₁).add h₀).mul_left ((Real.log ‖b‖)^2)).congr
    intro n
    simp only [pow_one]
    ring
  have hi' : IntegrableOn g (⋃ n, s n) dt := by
    apply integrableOn_iUnion_of_summable_integral_norm hi
    apply Summable.of_norm_bounded ht'
    intro n
    refine (norm_setIntegral_le_of_norm_le_const (C := (((n : ℝ) + 2) * (-Real.log ‖b‖))^2)
      (hsf n) (fun γ hγ => ?_)).trans ?_
    · simpa only [norm_norm] using hg n γ hγ
    · exact mul_le_mul_of_nonneg_left ((measureReal_mono Set.inter_subset_left (hf n).ne).trans
        (measureReal_diagonalBall_le hc hb hb' dt ht n)) (sq_nonneg _)
  have hz : IntegrableOn g {γ | d γ = 0} dt :=
    integrableOn_zero.congr_fun (fun γ hγ => by simp [g, f, show d γ = 0 from hγ])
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
/-- The logarithm of distance to a unit belongs to `L²` on compacta. -/
theorem memLp_log_diagonal {A : Set (diagonal F)} (hA : IsCompact A) :
    MemLp (fun γ : diagonal F => Real.log ‖γ.val.val 0 0 - c‖) 2 (dt.restrict A) := by
  obtain ⟨π⟩ := nonempty_uniformizer F
  let a := (π.val : F)
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr π.val.ne_zero
  have hi := integrableOn_log_sq_diagonalBall hc ha π.lt_one dt ht
  have hd : Continuous (fun γ : diagonal F => ‖γ.val.val 0 0 - c‖) := by fun_prop
  have hk := hA.inter_right (isClosed_le (continuous_const (y := ‖a‖)) hd)
  have hc' := hd.continuousOn.log (s := A ∩ {γ | ‖a‖ ≤ ‖γ.val.val 0 0 - c‖})
    (fun _ hγ => (lt_of_lt_of_le ha hγ.2).ne')
  apply (memLp_two_iff_integrable_sq hd.measurable.log.aestronglyMeasurable).mpr
  apply (((hc'.pow 2).integrableOn_compact hk).union hi).mono_set
  intro γ hγ
  rcases le_total ‖a‖ ‖γ.val.val 0 0 - c‖ with h | h
  · exact Or.inl ⟨hγ, h⟩
  · right
    change ‖γ.val.val 0 0 - c‖ ≤ ‖a‖ ^ (0 + 1)
    simpa using h

include ht in
/-- Logarithmic growth as the eigenvalues coalesce is locally square integrable. -/
theorem memLp_log_eigenGap {A : Set (diagonal F)} (hA : IsCompact A) :
    MemLp (fun γ => Real.log ‖eigenGap γ‖) 2 (dt.restrict A) := by
  have h₁ := memLp_log_diagonal (c := (1 : F)) norm_one dt ht hA
  have h₂ := memLp_log_diagonal (c := (-1 : F)) (by simp) dt ht hA
  have h₃ : MemLp (height F) 2 (dt.restrict A) := by
    apply (memLp_two_iff_integrable_sq continuous_height.aestronglyMeasurable).mpr
    exact (continuous_height.pow 2).continuousOn.integrableOn_compact hA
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

namespace Uniformizer

variable (π : Uniformizer F)

omit [LocallyCompactSpace F] [MeasurableSpace (diagonal F)] [BorelSpace (diagonal F)] in
theorem orbitalLoss_eq_one {γ : diagonal F} (h : ‖γ.val.val 0 0‖ ≠ 1) : π.orbitalLoss γ = 1 := by
  have he : γ.val.val 1 1 = (γ.val.val 0 0)⁻¹ :=
    eq_inv_of_mul_eq_one_left (diagonalEquiv.symm γ).inv_val
  have ha : 0 < ‖γ.val.val 0 0‖ := norm_pos_iff.mpr (diagonalEquiv.symm γ).ne_zero
  have hn : ‖γ.val.val 0 0‖ ≠ ‖-γ.val.val 1 1‖ := by
    rw [norm_neg, he, norm_inv]
    rcases h.lt_or_gt with h'|h'
    · exact (h'.trans (one_lt_inv_iff₀.mpr ⟨ha,h'⟩)).ne
    · exact ((inv_lt_one_of_one_lt₀ h').trans h').ne'
  unfold orbitalLoss
  rw [max_eq_left, add_zero]
  apply div_nonpos_of_nonpos_of_nonneg _ π.step_pos.le
  apply neg_nonpos.mpr
  apply Real.log_nonneg
  rw [eigenGap, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hn,
    norm_neg, he, norm_inv]
  exact le_max_iff.mpr (h.lt_or_gt.elim (fun h' => Or.inr (one_lt_inv_iff₀.mpr ⟨ha,h'⟩).le)
    (fun h' => Or.inl h'.le))

omit [LocallyCompactSpace F] [IsUltrametricDist F] in
theorem measurable_orbitalLoss : Measurable π.orbitalLoss := by
  have hd : Continuous (fun γ : diagonal F => ‖eigenGap γ‖) := by unfold eigenGap; fun_prop
  exact measurable_const.add (measurable_const.max (hd.measurable.log.neg.div_const _))

/-- The part of the orbital bound caused by eigenvalue collision. -/
def orbitalExcess (t : diagonal F) : ℝ := π.orbitalLoss t - 1

include ht in
/-- The excess over one is supported on the units and belongs to `L¹ ∩ L²`. -/
theorem integrable_orbitalLoss_sub_one :
    Integrable π.orbitalExcess dt ∧ MemLp π.orbitalExcess 2 dt := by
  let A := diagonalCutoff F 0
  have hk : IsCompact A := isCompact_diagonalCutoff _
  let u := π.orbitalExcess
  have hm : Measurable u := π.measurable_orbitalLoss.sub measurable_const
  have hs : A.indicator u = u := by
    funext t
    by_cases ht' : t ∈ A
    · exact Set.indicator_of_mem ht' _
    have hn : ‖t.val.val 0 0‖ ≠ 1 := by
      intro h
      apply ht'
      apply (mem_truncationSet_iff_radius _ _).mpr
      rw [cartanRadius_diagonal, height, h, Real.log_one]
    rw [Set.indicator_of_notMem ht', show u t = 0 by simp [u, orbitalExcess, π.orbitalLoss_eq_one hn]]
  have hi : MemLp u 2 (dt.restrict A) := by
    refine ((memLp_log_eigenGap dt ht hk).norm.mul_const π.step⁻¹).mono' hm.aestronglyMeasurable ?_
    refine ae_of_all _ fun t => ?_
    simp only [u, orbitalExcess, orbitalLoss, add_sub_cancel_left, Real.norm_eq_abs,
      abs_of_nonneg (le_max_left (0 : ℝ) _), div_eq_mul_inv]
    exact max_le (mul_nonneg (abs_nonneg _) (inv_nonneg.mpr π.step_pos.le))
      (mul_le_mul_of_nonneg_right (neg_le_abs _) (inv_nonneg.mpr π.step_pos.le))
  have : IsFiniteMeasure (dt.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hk.measure_lt_top⟩
  have h₁ : Integrable (A.indicator u) dt :=
    (integrable_indicator_iff hk.measurableSet).mpr (hi.integrable (by norm_num))
  have h₂ := (memLp_indicator_iff_restrict hk.measurableSet.nullMeasurableSet).mpr hi
  rw [hs] at h₁ h₂
  exact ⟨h₁, h₂⟩

end Uniformizer
end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
