import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoPivotBox
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoEllipticEntries
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoCartanGrowth
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTorusIntegral

/-! # Intersections of Cartan balls with conjugates -/

noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
local notation "G" => SpecialLinearGroup (Fin 2) F

/-- The determinant makes at least one of these two pivots large enough. -/
private theorem pivot_or_shear (x : G) {R : ℝ} (hR : 0 < R) (hx : cartanRadius x ≤ R) :
    R⁻¹ ≤ ‖x.val 0 0‖ ∨ R⁻¹ ≤ ‖(upperShear 1 * x).val 0 0‖ := by
  have h := (cartanRadius_le_iff _ _).mp hx
  have hd := x.property
  rw [det_fin_two] at hd
  have he : x.val 0 0 * (x.val 1 1 + x.val 0 1) -
      (upperShear 1 * x).val 0 0 * x.val 0 1 = 1 := by
    change x.val 0 0 * _ - ((upperShear (1 : F)).val * x.val) 0 0 * _ = _
    simp [upperShear, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hd
  have hs : ‖x.val 1 1 + x.val 0 1‖ ≤ R :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h 1 1) (h 0 1))
  by_contra! hn
  have hlt (a b : F) (ha : ‖a‖ < R⁻¹) (hb : ‖b‖ ≤ R) : ‖a * b‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_right ha hR).trans_eq (inv_mul_cancel₀ hR.ne'))
  have hsub (a b : F) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
    simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max a (-b)
  have hlt' := (hsub _ _).trans_lt
    (max_lt (hlt _ _ hn.1 hs) (hlt _ _ hn.2 (h 0 1)))
  rw [he, norm_one] at hlt'
  exact lt_irrefl _ hlt'

namespace Uniformizer

variable (π : Uniformizer F)
local notation "p" => (π.val : F)

/-- Points meeting both Cartan restrictions for a fixed conjugating element. -/
def cartanIntersection (n m : ℕ) (y : G) : Set G :=
  {x | x ∈ π.cartanBall n ∧ y⁻¹ * x * y ∈ π.cartanBall m}

private def band (n : ℕ) : Set (diagonal F) :=
  {t | ((-(n : ℤ) : ℤ) : ℝ) * π.step ≤ height F t ∧ height F t ≤ ((n : ℤ) : ℝ) * π.step}

omit [IsUltrametricDist F] in
private theorem mem_band_box {n : ℕ} {c : F} {x : G} (hx : cartanRadius x ≤ (‖p‖ ^ n)⁻¹)
    (hc : ‖x.val 1 0‖ ≤ ‖c‖) (ha : ((‖p‖ ^ n)⁻¹)⁻¹ ≤ ‖x.val 0 0‖) :
    x ∈ pivotBox (π.band n) (p^n)⁻¹ c := by
  rw [inv_inv] at ha
  have hp := pow_pos (norm_pos_iff.mpr π.val.ne_zero) n
  have h := (cartanRadius_le_iff _ _).mp hx
  have hn := norm_pos_iff.mp (hp.trans_le ha)
  refine ⟨hn, ?_, by rw [norm_inv, norm_pow]; exact h 0 1, hc⟩
  change _ ≤ Real.log ‖(torusParameter (x.val 0 0)).val.val 0 0‖ ∧
    Real.log ‖(torusParameter (x.val 0 0)).val.val 0 0‖ ≤ _
  rw [torusParameter_fst hn]
  have h₁ := Real.log_le_log hp ha
  have h₂ := Real.log_le_log (hp.trans_le ha) (h 0 0)
  rw [Real.log_pow] at h₁
  rw [Real.log_inv, Real.log_pow] at h₂
  simp only [Int.cast_neg, Int.cast_natCast, step, neg_mul, mul_neg, neg_neg]
  exact ⟨h₁,h₂⟩

private theorem cover_band {n : ℕ} {c : F} {x : G} (hx : cartanRadius x ≤ (‖p‖ ^ n)⁻¹)
    (hc : ‖x.val 1 0‖ ≤ ‖c‖) :
    x ∈ pivotBox (π.band n) (p^n)⁻¹ c ∪
      (fun z => upperShear 1 * z) ⁻¹' pivotBox (π.band n) (p^n)⁻¹ c := by
  rcases pivot_or_shear x (inv_pos.mpr (pow_pos (norm_pos_iff.mpr π.val.ne_zero) _)) hx with ha|ha
  · exact Or.inl (π.mem_band_box hx hc ha)
  · have hu : upperShear (1 : F) ∈ integral F := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [upperShear]
    refine Or.inr (π.mem_band_box (by rw [cartanRadius_mul_left _ hu]; exact hx) ?_ ha)
    change ‖((upperShear (1 : F)).val * x.val) 1 0‖ ≤ ‖c‖
    simpa [upperShear, Matrix.mul_apply, Fin.sum_univ_two] using hc

omit [IsUltrametricDist F] in
private theorem lower_entry {m k : ℕ} {y z : G} (hy : (‖p‖ ^ k)⁻¹ ≤ cartanRadius y)
    (hz : ‖z.val 1 0‖ * cartanRadius y ^ 2 ≤ (‖p‖ ^ m)⁻¹) :
    ‖z.val 1 0‖ ≤ ‖(p ^ m)⁻¹ * (p ^ k)^2‖ := by
  have hp := pow_pos (norm_pos_iff.mpr π.val.ne_zero) k
  rw [norm_mul, norm_inv, norm_pow, norm_pow, norm_pow, ← div_inv_eq_mul, ← inv_pow (‖p‖ ^ k)]
  exact (le_div_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hy 2) (norm_nonneg _)).trans hz)

variable [LocallyCompactSpace F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
  [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
  (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)

include ht in
/-- A bound for two independent radii and a lower bound on the size of the conjugator. -/
theorem measure_cartanIntersection_le (n m k : ℕ) {y : G} (hy : (‖p‖ ^ k)⁻¹ ≤ cartanRadius y) :
    dg (π.cartanIntersection n m y) ≤
      2 * (2 * (n : ℝ≥0∞) + 1) * haarScale (p^n)⁻¹ * haarScale ((p^m)⁻¹ * (p^k)^2) * dg (integral F) := by
  have := rightInvariant_group dg
  have hs : MeasurableSet (π.band n) :=
    ((isClosed_le continuous_const continuous_height).inter
      (isClosed_le continuous_height continuous_const)).measurableSet
  have ht' : dt (π.band n) = 2 * (n : ℝ≥0∞) + 1 := by
    have hcard : (Finset.Icc (-(n : ℤ)) n).card = 2*n+1 := by rw [Int.card_Icc]; omega
    rw [band, measure_height_segment dt ht π.step_pos π.generates, hcard]
    push_cast
    rfl
  let s := pivotBox (π.band n) (p^n)⁻¹ ((p^m)⁻¹ * (p^k)^2)
  let a := s ∪ (fun z => upperShear 1 * z) ⁻¹' s
  have hb := measure_pivotBox_le dg dt ht hs (p^n)⁻¹ ((p^m)⁻¹ * (p^k)^2)
  rw [ht'] at hb
  have hm : dg a ≤ 2 * dg s := by
    unfold a
    apply le_trans (measure_union_le _ _)
    rw [measure_preimage_mul, two_mul]
  apply le_trans _ (hm.trans ((mul_le_mul_right hb 2).trans_eq (by ac_rfl)))
  obtain ⟨u,hu,hu'⟩ := pivot_conjugate y
  rw [← measure_preimage_mul_right dg u a, ← measure_preimage_mul dg u⁻¹ ((fun x => x * u) ⁻¹' a)]
  apply measure_mono
  intro x hx
  refine π.cover_band (x := u⁻¹ * x * u) ?_
    (π.lower_entry hy ((hu' x).trans ((π.mem_cartanBall m _).mp hx.2)))
  rw [cartanRadius_mul_right _ hu, cartanRadius_mul_left _ ((integral F).inv_mem hu)]
  exact (π.mem_cartanBall n _).mp hx.1

private def signs (j : ℕ) : Set (diagonal F) :=
  diagonalBall 1 p j ∪ diagonalBall (-1) p j

include ht in
omit [LocallyCompactSpace F] in
private theorem measure_signs_le (j : ℕ) :
    dt (π.signs j) ≤ ENNReal.ofReal (2 * (1/2 : ℝ)^j) := by
  have hb := norm_pos_iff.mpr π.val.ne_zero
  have h (c : F) (hc : ‖c‖ = 1) : dt (diagonalBall c p j) ≤ ENNReal.ofReal ((1/2 : ℝ)^j) := by
    have hf := (lt_of_le_of_lt (measure_diagonalBall_le hc π.lt_one dt ht j) ENNReal.one_lt_top).ne
    exact (ENNReal.ofReal_toReal hf).symm.le.trans
      (ENNReal.ofReal_le_ofReal (measureReal_diagonalBall_le hc hb π.lt_one dt ht j))
  rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_union_le _ _).trans (add_le_add (h 1 norm_one) (h (-1) (by simp)))

omit [MeasurableSpace G] [BorelSpace G] in
private theorem near_sign {n m j : ℕ} {y z : G} (hz : z ∈ ellipticSet F)
    (hy : (‖p‖ ^ ((n+m+(j+1))*2))⁻¹ ≤ cartanRadius y)
    (hx : cartanRadius z ≤ (‖p‖ ^ n)⁻¹)
    (hc : ‖z.val 1 0‖ * cartanRadius y ^ 2 ≤ (‖p‖ ^ m)⁻¹) :
    z.val 0 0 ≠ 0 ∧ torusParameter (z.val 0 0) ∈ π.signs j := by
  have hp := norm_pos_iff.mpr π.val.ne_zero
  have hR (a : ℕ) : 1 ≤ (‖p‖ ^ a)⁻¹ :=
    one_le_inv_iff₀.mpr ⟨pow_pos hp _, pow_le_one₀ hp.le π.lt_one.le⟩
  have hmono {a b : ℕ} (h : a ≤ b) : (‖p‖ ^ a)⁻¹ ≤ (‖p‖ ^ b)⁻¹ := by
    rw [← inv_pow, ← inv_pow]
    exact pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨hp, π.lt_one.le⟩) h
  have hr : (‖p‖ ^ (n+m))⁻¹ ^ 2 ≤ (‖p‖ ^ (j+1)) ^ 2 * cartanRadius y := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
    rw [pow_mul, pow_add _ (n+m), mul_pow, mul_inv, mul_comm _ (((‖p‖ ^ (n+m)) ^ 2)⁻¹ * _),
      mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, inv_pow]
  have h := (mem_ellipticBox_of_bounds hz (hR (n+m)) ((hR _).trans hy)
    (pow_pos hp (j+1)).le hr (hx.trans (hmono (by omega))) (hc.trans (hmono (by omega)))).2.2
  have hn : z.val 0 0 ≠ 0 := by
    intro he
    have he' : 1 ≤ ‖p‖ ^ (j+1) := by simpa [he] using h
    exact not_le.mpr (pow_lt_one₀ hp.le π.lt_one (Nat.succ_ne_zero j)) he'
  refine ⟨hn, ?_⟩
  simpa only [signs, Set.mem_union, diagonalBall, Set.mem_ofPred_eq, torusParameter_fst hn] using h

include ht in
/-- On the elliptic locus, large conjugators give an additional geometric saving
in the pivot variable while preserving both off-diagonal scales. -/
theorem measure_cartanIntersection_far_le (n m j : ℕ) {y : G}
    (hy : (‖p‖ ^ ((n+m+(j+1))*2))⁻¹ ≤ cartanRadius y) :
    dg.restrict (ellipticSet F) (π.cartanIntersection n m y) ≤
      ENNReal.ofReal (2 * (1/2 : ℝ)^j) * haarScale (p^n)⁻¹ *
        haarScale ((p^m)⁻¹ * (p^((n+m+(j+1))*2))^2) * dg (integral F) := by
  have := rightInvariant_group dg
  have hs : MeasurableSet (π.signs j) :=
    (isClosed_diagonalBall _ _ _).measurableSet.union (isClosed_diagonalBall _ _ _).measurableSet
  let c := (p^m)⁻¹ * (p^((n+m+(j+1))*2))^2
  let s := pivotBox (π.signs j) (p^n)⁻¹ c
  have hb := measure_pivotBox_le dg dt ht hs (p^n)⁻¹ c
  apply le_trans _ (hb.trans (mul_le_mul_left (mul_le_mul_left
    (mul_le_mul_left (π.measure_signs_le dt ht j) _) _) _))
  obtain ⟨u,hu,hu'⟩ := pivot_conjugate y
  rw [Measure.restrict_apply' measurableSet_ellipticSet, ← measure_preimage_mul_right dg u s,
    ← measure_preimage_mul dg u⁻¹ ((fun x => x * u) ⁻¹' s)]
  apply measure_mono
  intro x hx
  have hr : cartanRadius (u⁻¹ * x * u) ≤ (‖p‖ ^ n)⁻¹ := by
    rw [cartanRadius_mul_right _ hu, cartanRadius_mul_left _ ((integral F).inv_mem hu)]
    exact (π.mem_cartanBall n _).mp hx.1.1
  have hc := (hu' x).trans ((π.mem_cartanBall m _).mp hx.1.2)
  obtain ⟨ha,hb'⟩ := π.near_sign (conjugate_mem_ellipticSet hx.2 u) hy hr hc
  refine ⟨ha, hb', ?_, π.lower_entry hy hc⟩
  rw [norm_inv, norm_pow]
  exact (cartanRadius_le_iff _ _).mp hr 0 1

end Uniformizer

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
