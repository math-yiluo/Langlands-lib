import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoEllipticSupport

/-! # Entry bounds for elliptic conjugates in two Cartan balls -/

noncomputable section

open Matrix Metric

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
local notation "G" => SpecialLinearGroup (Fin 2) F

/-- An elementary small-root argument by minimizing the residual on a compact ball. -/
theorem exists_root_add_sq [LocallyCompactSpace F] {z : F} (hz : ‖z‖ < 1) :
    ∃ t : F, t + t ^ 2 = z := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let f := fun t : F => z - t ^ 2
  let B := closedBall (0 : F) ‖z‖
  have hB (t : F) : t ∈ B ↔ ‖t‖ ≤ ‖z‖ := by simp [B]
  have hf : Set.MapsTo f B B := by
    intro t ht
    have ht' := (hB t).mp ht
    apply (hB _).mpr
    unfold f
    rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg, norm_pow, sq]
    exact max_le le_rfl ((mul_le_of_le_one_right (norm_nonneg _) (ht'.trans hz.le)).trans ht')
  have hc : Continuous (fun t => ‖f t - t‖) := by unfold f; fun_prop
  obtain ⟨t, ht, hm⟩ := (isCompact_closedBall (0 : F) ‖z‖).exists_isMinOn
    ⟨0, mem_closedBall_self (norm_nonneg _)⟩ hc.continuousOn
  have he : f t = t := by
    by_contra h
    have hsum : ‖f t + t‖ < 1 := (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (((hB _).mp (hf ht)).trans_lt hz) (((hB t).mp ht).trans_lt hz))
    have heq : f (f t) - f t = -(f t - t) * (f t + t) := by unfold f; ring
    have hmin : ‖f t - t‖ ≤ ‖f (f t) - f t‖ := hm (hf ht)
    rw [heq, norm_mul, norm_neg] at hmin
    exact (not_lt.mpr hmin) (mul_lt_of_lt_one_right (norm_sub_pos_iff.mpr h) hsum)
  exact ⟨t, by unfold f at he; linear_combination -he⟩

/-- A gap larger than the geometric mean of the two off-diagonal entries forces a root. -/
theorem elliptic_diagonal_gap [LocallyCompactSpace F] {x : G} (hx : x ∈ ellipticSet F) :
    ‖x.val 0 0 - x.val 1 1‖ ^ 2 ≤ ‖x.val 0 1‖ * ‖x.val 1 0‖ := by
  by_contra! h
  let d := x.val 0 0 - x.val 1 1
  have hd : d ^ 2 ≠ 0 := norm_pos_iff.mp (by
    rw [norm_pow]; exact lt_of_le_of_lt (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h)
  have hz : ‖x.val 0 1 * x.val 1 0 / d ^ 2‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr hd), norm_pow, norm_mul]
    exact h
  obtain ⟨t, ht⟩ := exists_root_add_sq hz
  have he := (eq_div_iff hd).mp ht
  have hdet := x.property
  rw [det_fin_two] at hdet
  apply hx (x.val 0 0 + d * t)
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply]
  unfold d at *
  linear_combination he - hdet

/-- A compact change of basis controls the lower left entry by the radius after conjugation. -/
theorem pivot_conjugate (y : G) :
    ∃ k ∈ integral F, ∀ x : G, ‖(k⁻¹ * x * k).val 1 0‖ * cartanRadius y ^ 2 ≤
      cartanRadius (y⁻¹ * x * y) := by
  obtain ⟨k, hk, l, hl, t, rfl⟩ := cartan y
  let w : G := ⟨!![0, 1; -1, 0], by simp [det_fin_two]⟩
  have hw : w ∈ integral F := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [w]
  have he : cartanRadius (k * t.val * l) = max ‖t.val.val 0 0‖ ‖t.val.val 1 1‖ := by
    rw [cartanRadius_mul_right _ hl, cartanRadius_mul_left _ hk]
    simp [cartanRadius, rowNorm, t.property.1, t.property.2]
  have hf (x : G) : cartanRadius ((k * t.val * l)⁻¹ * x * (k * t.val * l)) =
      cartanRadius (t.val⁻¹ * (k⁻¹ * x * k) * t.val) := by
    rw [show (k * t.val * l)⁻¹ * x * (k * t.val * l) =
        l⁻¹ * (t.val⁻¹ * (k⁻¹ * x * k) * t.val) * l by group,
      cartanRadius_mul_right _ hl, cartanRadius_mul_left _ ((integral F).inv_mem hl)]
  rcases max_choice ‖t.val.val 0 0‖ ‖t.val.val 1 1‖ with h | h
  · refine ⟨k, hk, fun x => ?_⟩
    have h₀ (z : G) : (t.val⁻¹ * z * t.val).val 1 0 = z.val 1 0 * t.val.val 0 0 ^ 2 := by
      change (adjugate t.val.val * z.val * t.val.val) 1 0 = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp [adjugate_fin_two, t.property.1, t.property.2]
      ring
    rw [he, h, hf, ← norm_pow, ← norm_mul, ← h₀]
    exact (cartanRadius_le_iff _ _).mp le_rfl 1 0
  · refine ⟨k*w, (integral F).mul_mem hk hw, fun x => ?_⟩
    have h₁ (z : G) : (t.val⁻¹ * z * t.val).val 0 1 = z.val 0 1 * t.val.val 1 1 ^ 2 := by
      change (adjugate t.val.val * z.val * t.val.val) 0 1 = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp [adjugate_fin_two, t.property.1, t.property.2]
      ring
    have hw' (z : G) : (w⁻¹ * z * w).val 1 0 = -z.val 0 1 := by
      change (adjugate w.val * z.val * w.val) 1 0 = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      simp [adjugate_fin_two, w]
    rw [he, h, hf, show (k*w)⁻¹ * x * (k*w) = w⁻¹ * (k⁻¹*x*k) * w by group,
      hw', norm_neg, ← norm_pow, ← norm_mul, ← h₁]
    exact (cartanRadius_le_iff _ _).mp le_rfl 0 1

/-- A region near upper triangular matrices with first diagonal entry near a sign. -/
def ellipticBox (R ε : ℝ) : Set G :=
  {x | cartanRadius x ≤ R ∧ ‖x.val 1 0‖ ≤ ε^4 ∧
    (‖x.val 0 0 - 1‖ ≤ ε ∨ ‖x.val 0 0 - -1‖ ≤ ε)}

/-- The elliptic gap inequality forces the pivot near a sign when the
lower left entry is small relative to the radius. -/
theorem mem_ellipticBox_of_bounds [LocallyCompactSpace F] {x : G} (hx : x ∈ ellipticSet F)
    {R L ε : ℝ} (hR : 1 ≤ R) (hL : 1 ≤ L) (hε : 0 ≤ ε) (hr : R ^ 2 ≤ ε ^ 2 * L)
    (hxR : cartanRadius x ≤ R) (hc : ‖x.val 1 0‖ * L^2 ≤ R) : x ∈ ellipticBox R ε := by
  have hl := zero_lt_one.trans_le hL
  have hR' := zero_lt_one.trans_le hR
  have h₁ := (cartanRadius_le_iff _ _).mp hxR
  have h₂ : ‖x.val 1 0‖ ≤ ε ^ 4 := by
    apply le_of_mul_le_mul_right _ (pow_pos hl 2)
    calc
      _ ≤ R := hc
      _ ≤ (R ^ 2) ^ 2 := (le_self_pow₀ hR (by decide : (2 : ℕ) ≠ 0)).trans
        (le_self_pow₀ (one_le_pow₀ hR) (by decide : (2 : ℕ) ≠ 0))
      _ ≤ (ε ^ 2 * L) ^ 2 := pow_le_pow_left₀ (sq_nonneg R) hr _
      _ = _ := by ring
  refine ⟨hxR, h₂, ?_⟩
  have h₃ : ‖x.val 0 0 - x.val 1 1‖ * L ≤ R := by
    apply le_of_sq_le_sq _ hR'.le
    rw [mul_pow]
    calc
      _ ≤ ‖x.val 0 1‖ * ‖x.val 1 0‖ * L ^ 2 :=
        mul_le_mul_of_nonneg_right (elliptic_diagonal_gap hx) (sq_nonneg L)
      _ ≤ R ^ 2 := by rw [mul_assoc, sq R]; gcongr; exact h₁ 0 1
  have h₄ : ‖x.val 1 0‖ * L ≤ R :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hL (by decide : (2 : ℕ) ≠ 0)) (norm_nonneg _)).trans hc
  have hdet := x.property
  rw [det_fin_two] at hdet
  have he : (x.val 0 0 - 1) * (x.val 0 0 - -1) =
      x.val 0 0 * (x.val 0 0 - x.val 1 1) + x.val 0 1 * x.val 1 0 := by
    linear_combination hdet
  have h₅ : ‖x.val 0 0 - 1‖ * ‖x.val 0 0 - -1‖ ≤ ε^2 := by
    rw [← norm_mul, he]
    apply le_of_mul_le_mul_right _ hl
    apply le_trans _ hr
    apply le_trans (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hl.le)
    rw [max_mul_of_nonneg _ _ hl.le, norm_mul, norm_mul, mul_assoc, mul_assoc, sq R]
    exact max_le (mul_le_mul (h₁ 0 0) h₃ (by positivity) hR'.le)
      (mul_le_mul (h₁ 0 1) h₄ (by positivity) hR'.le)
  by_contra! hn
  rw [sq] at h₅
  exact (not_lt.mpr h₅) ((mul_le_mul_of_nonneg_right hn.1.le hε).trans_lt
    (mul_lt_mul_of_pos_left hn.2 (hε.trans_lt hn.1)))

/-- A single change of basis for each conjugating element controls the whole elliptic section. -/
theorem ellipticBox_section [LocallyCompactSpace F] (y : G) {R ε : ℝ} (hR : 1 ≤ R)
    (hε : 0 ≤ ε) (hr : R ^ 2 ≤ ε ^ 2 * cartanRadius y) :
    ∃ k ∈ integral F, ∀ x ∈ ellipticSet F, cartanRadius x ≤ R →
      cartanRadius (y⁻¹ * x * y) ≤ R → k⁻¹ * x * k ∈ ellipticBox R ε := by
  obtain ⟨k, hk, h⟩ := pivot_conjugate y
  have hy : 1 ≤ cartanRadius y := by
    obtain ⟨i, hi, j, hj, t, rfl⟩ := cartan y
    rw [cartanRadius_mul_right _ hj, cartanRadius_mul_left _ hi, cartanRadius_diagonal]
    exact Real.one_le_exp (abs_nonneg _)
  refine ⟨k, hk, fun x hx hxR hyR =>
    mem_ellipticBox_of_bounds (conjugate_mem_ellipticSet hx k) hR hy hε hr ?_ ((h x).trans hyR)⟩
  rw [cartanRadius_mul_right _ hk, cartanRadius_mul_left _ ((integral F).inv_mem hk)]
  exact hxR

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
