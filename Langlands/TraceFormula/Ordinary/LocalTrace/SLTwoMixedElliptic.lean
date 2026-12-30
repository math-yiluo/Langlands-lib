import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoCartanIntersection

/-! # A two-radius bound for the elliptic geometric integral -/

noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] (π : Uniformizer F)
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "p" => (π.val : F)

/-- The pairs on which the two Cartan tests in the geometric integral are both one. -/
def cartanPairs (n m : ℕ) : Set (G × G) :=
  {z | z.1 ∈ π.cartanIntersection n m z.2}

private def shell (k : ℕ) : Set G :=
  π.cartanBall (k*2+2) ∩ {y | (‖p‖ ^ (k*2))⁻¹ ≤ cartanRadius y}

private def shellPairs (n m k : ℕ) : Set (G × G) :=
  π.cartanPairs n m ∩ Prod.snd ⁻¹' π.shell k

/-- Every group element belongs to some Cartan ball. -/
theorem exists_mem_cartanBall (y : G) : ∃ n : ℕ, y ∈ π.cartanBall n := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (cartanRadius y)
    (one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr π.val.ne_zero, π.lt_one⟩)
  exact ⟨n, (π.mem_cartanBall _ _).mpr (by rw [← inv_pow]; exact hn.le)⟩

theorem cartanBall_mono : Monotone π.cartanBall := by
  intro a b hab y hy
  rw [π.mem_cartanBall, ← inv_pow] at hy ⊢
  exact hy.trans (pow_le_pow_right₀ (one_lt_inv_iff₀.mpr
    ⟨norm_pos_iff.mpr π.val.ne_zero, π.lt_one⟩).le hab)

private theorem shell_cover (y : G) : ∃ k, y ∈ π.shell k := by
  classical
  have he : ∃ k : ℕ, y ∈ π.cartanBall (k*2+2) := by
    obtain ⟨n,hn⟩ := π.exists_mem_cartanBall y
    exact ⟨n,π.cartanBall_mono (by omega) hn⟩
  refine ⟨Nat.find he, Nat.find_spec he, ?_⟩
  change (‖p‖ ^ (Nat.find he * 2))⁻¹ ≤ cartanRadius y
  cases hk : Nat.find he with
  | zero =>
    obtain ⟨i, hi, j, hj, t, rfl⟩ := cartan y
    rw [cartanRadius_mul_right _ hj, cartanRadius_mul_left _ hi, cartanRadius_diagonal,
      zero_mul, pow_zero, inv_one]
    exact Real.one_le_exp (abs_nonneg _)
  | succ k =>
    have h := Nat.find_min he (show k < Nat.find he by omega)
    rw [π.mem_cartanBall, not_le] at h
    rw [Nat.succ_mul]
    exact h.le

private theorem pairs_cover (n m : ℕ) : π.cartanPairs n m ⊆
    (⋃ k ∈ Finset.range (n+m+1), π.shellPairs n m k) ∪
      ⋃ j : ℕ, π.shellPairs n m (n+m+(j+1)) := by
  intro z hz
  obtain ⟨k,hk⟩ := π.shell_cover z.2
  by_cases h : k < n+m+1
  · exact Or.inl (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr h, hz, hk⟩)
  · refine Or.inr (Set.mem_iUnion.mpr ⟨k-(n+m+1), ?_⟩)
    rw [show n+m+(k-(n+m+1)+1) = k by omega]
    exact ⟨hz,hk⟩

variable [LocallyCompactSpace F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
  [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]

local notation "μ" => Measure.prod (dg.restrict (ellipticSet F)) dg

/-- Joint measurability of the two Cartan cuts. -/
theorem measurableSet_cartanPairs (n m : ℕ) : MeasurableSet (π.cartanPairs n m) := by
  have := secondCountable_group (F := F)
  have h : Continuous (fun z : G × G => z.2⁻¹ * z.1 * z.2) := by fun_prop
  exact ((π.isCompact_cartanBall n).measurableSet.preimage measurable_fst).inter
    ((π.isCompact_cartanBall m).measurableSet.preimage h.measurable)

private def massScale (n m : ℕ) : ℝ≥0∞ :=
  (dg (integral F))^2 * haarScale (((p^2)⁻¹)^2) * haarScale (p^n)⁻¹ * haarScale (p^m)⁻¹

omit [IsUltrametricDist F] [MeasurableSpace G] [BorelSpace G] in
private theorem cancel_scale (m k : ℕ) :
    haarScale ((p^m)⁻¹ * (p^(k*2))^2) * haarScale (((p^(k*2+2))⁻¹)^2) =
      haarScale (p^m)⁻¹ * haarScale (((p^2)⁻¹)^2) := by
  rw [← haarScale_mul, ← haarScale_mul, pow_add p (k*2)]
  congr 1
  have hp := π.val.ne_zero
  field_simp

private theorem measure_shellPairs_le (n m k : ℕ) {A : ℝ≥0∞}
    (h : ∀ y : G, (‖p‖ ^ (k*2))⁻¹ ≤ cartanRadius y →
      dg.restrict (ellipticSet F) (π.cartanIntersection n m y) ≤
        A * haarScale (p^n)⁻¹ * haarScale ((p^m)⁻¹ * (p^(k*2))^2) * dg (integral F)) :
    μ (π.shellPairs n m k) ≤ A * (2 * ((k*2+2 : ℕ) : ℝ≥0∞) + 1) * π.massScale dg n m := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have hs : MeasurableSet (π.shell k) := (π.isCompact_cartanBall _).measurableSet.inter
    (isClosed_le continuous_const continuous_cartanRadius).measurableSet
  have hm : MeasurableSet (π.shellPairs n m k) :=
    (π.measurableSet_cartanPairs n m).inter (hs.preimage measurable_snd)
  let B := A * haarScale (p^n)⁻¹ * haarScale ((p^m)⁻¹ * (p^(k*2))^2) * dg (integral F)
  have h₁ : μ (π.shellPairs n m k) ≤ B * dg (π.shell k) := by
    rw [Measure.prod_apply_symm hm, ← setLIntegral_const, ← lintegral_indicator hs]
    apply lintegral_mono
    intro y
    change dg.restrict (ellipticSet F) ((fun x => (x,y)) ⁻¹' π.shellPairs n m k) ≤ _
    by_cases hy : y ∈ π.shell k
    · rw [Set.indicator_of_mem hy]
      exact (measure_mono (fun _ hx => hx.1)).trans (h y hy.2)
    · have he : (fun x => (x,y)) ⁻¹' π.shellPairs n m k = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hx => hy hx.2
      rw [he, measure_empty]
      exact bot_le
  have h₂ : dg (π.shell k) ≤ dg (π.cartanBall (k*2+2)) := measure_mono Set.inter_subset_left
  apply le_trans h₁
  apply le_trans (mul_le_mul_right (h₂.trans (π.measure_cartanBall_le dg _)) B)
  apply le_of_eq
  unfold massScale B
  rw [mul_assoc (_ * _) (haarScale (p^n)⁻¹) (haarScale (p^m)⁻¹)]
  conv_rhs =>
    rw [show dg (integral F) ^ 2 * haarScale (((p^2)⁻¹)^2) * (haarScale (p^n)⁻¹ * haarScale (p^m)⁻¹) =
      dg (integral F) ^ 2 * haarScale (p^n)⁻¹ * (haarScale (p^m)⁻¹ * haarScale (((p^2)⁻¹)^2)) by ac_rfl,
      ← π.cancel_scale m k, sq]
  unfold haarScale
  ac_rfl

private def tailFactor (j : ℕ) : ℝ := (20 * (j + 1 : ℝ)) * (1/2 : ℝ)^j

private theorem summable_tailFactor : Summable tailFactor := by
  have half : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 half
  have h₂ := summable_geometric_of_norm_lt_one half
  apply ((h₁.add h₂).mul_left 20).congr
  intro n
  unfold tailFactor
  ring

private theorem near_factor (n m k : ℕ) (hk : k < n+m+1) :
    2 * (2 * (n : ℝ≥0∞) + 1) * (2 * ((k*2+2 : ℕ) : ℝ≥0∞) + 1) ≤
      20 * ((n+m+1 : ℕ) : ℝ≥0∞)^2 := by
  have h : 2 * (2*n+1) * (2*(k*2+2)+1) ≤ 20 * (n+m+1)^2 := by
    calc
      _ ≤ 2 * (2*(n+m+1)) * (5*(n+m+1)) := by gcongr <;> omega
      _ = _ := by ring
  exact_mod_cast h

private theorem far_factor (n m j : ℕ) :
    ENNReal.ofReal (2 * (1/2 : ℝ)^j) * (2 * (((n+m+(j+1))*2+2 : ℕ) : ℝ≥0∞) + 1) ≤
      ENNReal.ofReal (tailFactor j) * ((n+m+1 : ℕ) : ℝ≥0∞)^3 := by
  have h : 2 * (2*((n+m+(j+1))*2+2)+1) ≤ 20 * (j+1) * (n+m+1)^3 := by
    apply le_trans _ (Nat.mul_le_mul_left (20*(j+1)) (le_self_pow₀ (show 1 ≤ n+m+1 by omega)
      (by decide : (3 : ℕ) ≠ 0)))
    nlinarith
  unfold tailFactor
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    mul_right_comm, mul_right_comm _ (ENNReal.ofReal ((1/2 : ℝ)^j))]
  apply mul_le_mul_left
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  exact_mod_cast h

variable (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
  (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)

include ht in
private theorem near_sum (n m : ℕ) :
    μ (⋃ k ∈ Finset.range (n+m+1), π.shellPairs n m k) ≤
      20 * ((n+m+1 : ℕ) : ℝ≥0∞)^3 * π.massScale dg n m := by
  apply le_trans (measure_biUnion_finset_le _ _)
  calc
    _ ≤ ∑ _k ∈ Finset.range (n+m+1), 20 * ((n+m+1 : ℕ) : ℝ≥0∞)^2 * π.massScale dg n m := by
      apply Finset.sum_le_sum
      intro k hk
      apply le_trans (π.measure_shellPairs_le dg n m k (A := 2 * (2 * (n : ℝ≥0∞) + 1)) ?_)
      · exact mul_le_mul_left (near_factor n m k (Finset.mem_range.mp hk)) _
      intro y hy
      exact (Measure.restrict_le_self _).trans (π.measure_cartanIntersection_le dg dt ht n m _ hy)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

include ht in
private theorem far_sum (n m : ℕ) :
    μ (⋃ j : ℕ, π.shellPairs n m (n+m+(j+1))) ≤
      (∑' j : ℕ, ENNReal.ofReal (tailFactor j)) * ((n+m+1 : ℕ) : ℝ≥0∞)^3 * π.massScale dg n m := by
  apply le_trans (measure_iUnion_le _)
  rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro j
  exact (π.measure_shellPairs_le dg n m (n+m+(j+1))
    (fun _ hy => π.measure_cartanIntersection_far_le dg dt ht n m j hy)).trans
      (mul_le_mul_left (far_factor n m j) _)

include ht in
/-- The elliptic mass at two radii grows at most cubically after removing one
field scale from each test. -/
theorem measure_cartanPairs_bound :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n m : ℕ, μ (π.cartanPairs n m) ≤
      C * ((n+m+1 : ℕ) : ℝ≥0∞)^3 * haarScale (p^n)⁻¹ * haarScale (p^m)⁻¹ := by
  have := locallyCompact_group (F := F)
  let A := 20 + ∑' j : ℕ, ENNReal.ofReal (tailFactor j)
  refine ⟨A * (dg (integral F))^2 * haarScale (((p^2)⁻¹)^2), ?_, fun n m => ?_⟩
  · have ha : A ≠ ∞ := ENNReal.add_ne_top.mpr ⟨by simp, summable_tailFactor.tsum_ofReal_lt_top.ne⟩
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ha (ENNReal.pow_ne_top
      isCompact_integral.measure_lt_top.ne)) (haarScale_ne_top _)
  apply le_trans (measure_mono (π.pairs_cover n m))
  apply le_trans (measure_union_le _ _)
  apply le_trans (add_le_add (π.near_sum dg dt ht n m) (π.far_sum dg dt ht n m))
  rw [← add_mul, ← add_mul]
  unfold A massScale
  exact le_of_eq (by ac_rfl)

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
