import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSphericalMeasure

/-! # A linear polynomial bound for the spherical function on nonarchimedean SL₂ -/

noncomputable section

open Matrix MeasureTheory Langlands.HarishChandraSchwartz
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "K" => integral F

omit [IsUltrametricDist F] in
private theorem diagonal_det (m : diagonal F) : m.val.val 0 0 * m.val.val 1 1 = 1 := by
  have h := m.val.property
  rw [det_fin_two, m.property.1, zero_mul, sub_zero] at h
  exact h

/-- Choose the Cartan representative with contracting second coordinate. -/
theorem cartan_dominant (x : G) : ∃ k ∈ integral F, ∃ l ∈ integral F, ∃ m : diagonal F,
    x = k * m.val * l ∧ ‖m.val.val 1 1‖ ≤ 1 := by
  obtain ⟨k,hk,l,hl,m,rfl⟩ := cartan x
  by_cases h : ‖m.val.val 1 1‖ ≤ 1
  · exact ⟨k,hk,l,hl,m,rfl,h⟩
  have hu : ‖m.val.val 0 0‖ ≤ 1 := by
    have hd := congrArg norm (diagonal_det m)
    rw [norm_mul, norm_one] at hd
    exact (le_mul_of_one_le_right (norm_nonneg _) (le_of_not_ge h)).trans_eq hd
  let w := columnSwap F
  have hw : w ∈ integral F := columnSwap_mem_integral
  have he : w * m.val * w ∈ diagonal F := by
    change (w.val * m.val.val * w.val) 0 1 = 0 ∧ (w.val * m.val.val * w.val) 1 0 = 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [w, columnSwap, m.property.1, m.property.2]
  refine ⟨k * w⁻¹, (integral F).mul_mem hk ((integral F).inv_mem hw),
    w⁻¹ * l, (integral F).mul_mem ((integral F).inv_mem hw) hl, ⟨_,he⟩, ?_, ?_⟩
  · change k * m.val * l = k * w⁻¹ * (w * m.val * w) * (w⁻¹ * l)
    group
  · change ‖(w.val * m.val.val * w.val) 1 1‖ ≤ 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simpa [w, columnSwap] using hu

namespace Uniformizer

variable (π : Uniformizer F)
local notation "p" => (π.val : F)

omit [IsUltrametricDist F] in
theorem exists_norm_pow {x : F} (hx : x ≠ 0) (h : ‖x‖ ≤ 1) : ∃ j : ℕ, ‖x‖ = ‖p^j‖ := by
  let u := Units.mk0 x hx
  have he : Real.log ‖x‖ = -(π.ord u : ℝ) * π.step := π.log_norm u
  have hn : 0 ≤ π.ord u := by
    have hlog := Real.log_nonpos (norm_nonneg _) h
    rw [he, neg_mul, neg_nonpos] at hlog
    exact_mod_cast nonneg_of_mul_nonneg_left hlog π.step_pos
  refine ⟨(π.ord u).toNat, ?_⟩
  apply Real.log_injOn_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr (pow_ne_zero _ π.val.ne_zero))
  rw [he, norm_pow, Real.log_pow, ← Int.cast_natCast, Int.toNat_of_nonneg hn, step]
  ring

omit [IsUltrametricDist F] in
private theorem norm_pow_le_one (j : ℕ) : ‖p^j‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) π.lt_one.le

private theorem dominant_level (m : diagonal F) (hm : ‖m.val.val 1 1‖ ≤ 1) :
    ‖m.val.val 1 1‖ = ‖p ^ π.cartanLevel m.val‖ := by
  have hd := diagonal_det m
  have hp := norm_pos_iff.mpr (right_ne_zero_of_mul_eq_one hd)
  obtain ⟨n, hn⟩ := π.exists_norm_pow (norm_pos_iff.mp hp) hm
  have hr : cartanRadius m.val = (‖p‖^n)⁻¹ := by
    have he := eq_inv_of_mul_eq_one_left hd
    have hle := hm.trans (one_le_inv₀ hp |>.mpr hm)
    simp only [cartanRadius, rowNorm, m.property.1, m.property.2, he, norm_inv, norm_zero,
      max_eq_left (inv_nonneg.mpr hp.le), max_eq_right hp.le, max_eq_left hle]
    rw [hn, norm_pow]
  have he : π.cartanLevel m.val = n := by
    refine le_antisymm ((π.cartanLevel_le).mpr ((π.mem_cartanBall _ _).mpr hr.le)) ?_
    have h := (π.mem_cartanBall _ _).mp (π.mem_cartanLevel m.val)
    have hπ := norm_pos_iff.mpr π.val.ne_zero
    rw [hr, inv_le_inv₀ (pow_pos hπ _) (pow_pos hπ _),
      pow_le_pow_iff_right_of_lt_one₀ hπ π.lt_one] at h
    exact h
  exact he.symm ▸ hn

private theorem dominant_row (m : diagonal F) (k : K) :
    rowNorm F (k.val * m.val) 1 = max (‖k.val.val 1 0‖ * ‖m.val.val 0 0‖)
      (‖k.val.val 1 1‖ * ‖m.val.val 1 1‖) := by
  simp [rowNorm, Matrix.mul_apply, Fin.sum_univ_two, m.property.1, m.property.2, norm_mul]

/-- An index at which the entry is still in the ball and the row norm is large enough. -/
private theorem entry_index (m : diagonal F) (hm : ‖m.val.val 1 1‖ ≤ 1) (k : K) :
    ∃ j ≤ 2 * π.cartanLevel m.val, ‖k.val.val 1 0‖ ≤ ‖p^j‖ ∧
      ‖p^j * m.val.val 0 0‖ ≤ rowNorm F (k.val * m.val) 1 := by
  let n := π.cartanLevel m.val
  rw [dominant_row]
  rcases lt_or_ge ‖k.val.val 1 0‖ ‖p^(2*n)‖ with h | h
  · refine ⟨2*n, le_rfl, h.le, le_trans ?_ (le_max_right _ _)⟩
    have hu := (diagonal_units_of_small_entry k (h.trans_le (π.norm_pow_le_one _))).2
    have hd := congrArg norm (diagonal_det m)
    rw [norm_mul, norm_one] at hd
    rw [hu, one_mul, norm_mul, two_mul, pow_add, norm_mul, ← π.dominant_level m hm]
    rw [mul_assoc, mul_comm ‖m.val.val 1 1‖ ‖m.val.val 0 0‖, hd, mul_one]
  · have hp := norm_pos_iff.mpr (pow_ne_zero (2*n) π.val.ne_zero)
    obtain ⟨j,hj⟩ := π.exists_norm_pow (norm_pos_iff.mp (hp.trans_le h)) (k.property 1 0)
    rw [hj, norm_pow, norm_pow, pow_le_pow_iff_right_of_lt_one₀
      (norm_pos_iff.mpr π.val.ne_zero) π.lt_one] at h
    exact ⟨j, h, hj.le, by rw [norm_mul, ← hj]; exact le_max_left _ _⟩

variable [LocallyCompactSpace F]

/-- The contribution for one ball in the estimate on the spherical integrand.
The constant on the ball compensates for its additive volume. -/
def sphericalSummand (n j : ℕ) : integral F → ℝ :=
  {k : integral F | ‖k.val.val 1 0‖ ≤ ‖p^j‖}.indicator fun _ =>
    normalizedAbs F (p^n) / normalizedAbs F (p^j)

private theorem summand_nonneg (n j : ℕ) (k : K) : 0 ≤ π.sphericalSummand n j k :=
  Set.indicator_nonneg (fun _ _ => div_nonneg (normalizedAbs_nonneg _) (normalizedAbs_nonneg _)) _

private theorem iwasawaWeight_le_sum (m : diagonal F) (hm : ‖m.val.val 1 1‖ ≤ 1) (k : K) :
    iwasawaWeight upperIwasawa (upperModulus F) (k.val * m.val) ≤
      ∑ j ∈ Finset.range (2 * π.cartanLevel m.val + 1), π.sphericalSummand (π.cartanLevel m.val) j k := by
  obtain ⟨j,hj,hk,hr⟩ := π.entry_index m hm k
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => π.sphericalSummand (π.cartanLevel m.val) i k)
    (fun i _ => π.summand_nonneg _ i k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  obtain ⟨a,ha⟩ := exists_rowNorm (k.val * m.val)
  rw [ha] at hr
  change k ∈ {z : integral F | ‖z.val.val 1 0‖ ≤ ‖p^j‖} at hk
  rw [upperWeight_eq _ ha, sphericalSummand, Set.indicator_of_mem hk]
  have hn := mul_ne_zero (pow_ne_zero j π.val.ne_zero) (left_ne_zero_of_mul_eq_one (diagonal_det m))
  refine le_trans (inv_anti₀ (normalizedAbs_pos hn) (normalizedAbs_mono hr)) ?_
  rw [normalizedAbs_mul, _root_.mul_inv_rev, ← normalizedAbs_inv,
    ← eq_inv_of_mul_eq_one_right (diagonal_det m),
    normalizedAbs_eq_of_norm_eq (π.dominant_level m hm), div_eq_mul_inv]

attribute [local instance] compactSpace_integral

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]

private theorem integral_summand (n j : ℕ) :
    Integrable (π.sphericalSummand n j) (normalizedHaar (integral F)) ∧
    (∫ k, π.sphericalSummand n j k ∂normalizedHaar (integral F)) ≤ normalizedAbs F (p^n) := by
  have hs : MeasurableSet {k : integral F | ‖k.val.val 1 0‖ ≤ ‖p^j‖} :=
    (isClosed_le (show Continuous (fun k : integral F => ‖k.val.val 1 0‖) by fun_prop)
      continuous_const).measurableSet
  refine ⟨(integrable_const _).indicator hs, ?_⟩
  have h := ENNReal.toReal_mono (haarScale_ne_top _) (smallEntry_le (π.norm_pow_le_one j))
  rw [haarScale, ENNReal.toReal_ofReal (normalizedAbs_nonneg _)] at h
  rw [sphericalSummand, integral_indicator_const _ hs, smul_eq_mul, measureReal_def]
  have hp := normalizedAbs_pos (pow_ne_zero j π.val.ne_zero)
  refine (mul_le_mul_of_nonneg_right h (div_nonneg (normalizedAbs_nonneg _) hp.le)).trans_eq ?_
  exact mul_div_cancel₀ _ hp.ne'

private theorem spherical_dominant (m : diagonal F) (hm : ‖m.val.val 1 1‖ ≤ 1) :
    spherical m.val ≤ (2 * π.cartanLength m.val + 1) * π.cartanWeight m.val := by
  let n := π.cartanLevel m.val
  let s := Finset.range (2*n+1)
  have hi (j : ℕ) (_ : j ∈ s) := (π.integral_summand n j).1
  unfold spherical xi
  refine le_trans (integral_mono (integrable_iwasawaWeight_mul upperModulus_integral isOpen_integral _)
    (integrable_finsetSum s hi) (π.iwasawaWeight_le_sum m hm)) ?_
  rw [integral_finsetSum s hi]
  refine (Finset.sum_le_sum (fun j _ => (π.integral_summand n j).2)).trans_eq ?_
  simp [s,n,cartanWeight,cartanLength]

/-- The spherical function is at most a linear factor times the Cartan weight. -/
theorem spherical_le_cartanWeight (x : G) :
    spherical x ≤ (2 * π.cartanLength x + 1) * π.cartanWeight x := by
  obtain ⟨k,hk,l,hl,m,rfl,hm⟩ := cartan_dominant x
  unfold spherical cartanLength cartanWeight
  rw [xi_mul_mul upperModulus_integral hk hl, π.cartanLevel_integral hk hl]
  exact π.spherical_dominant m hm

end Uniformizer

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
