import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoEllipticBoxVolume
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoCartanGrowth
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSplitBound

/-! # Absolute convergence of the elliptic Cartan density -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate
open scoped ENNReal

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "B" => TruncationData.truncationSet (truncationData F)

/-- Both group cutoffs, with the conjugating variable restricted to a set. -/
def cutoffPairs (T : ℝ) (s : Set G) : Set (G × G) :=
  {p | p.1 ∈ B T ∧ p.2⁻¹ * p.1 * p.2 ∈ B T ∧ p.2 ∈ s}

variable [LocallyCompactSpace F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
  [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]

local notation "μ" => Measure.prod (dg.restrict (ellipticSet F)) dg

theorem measurableSet_cutoffPairs (T : ℝ) {s : Set G} (hs : MeasurableSet s) :
    MeasurableSet (cutoffPairs T s) := by
  have := secondCountable_group (F := F)
  have hb := (isCompact_truncationSet (K := F) T).measurableSet
  have h : Continuous (fun p : G × G => p.2⁻¹ * p.1 * p.2) := by fun_prop
  exact (hb.preimage measurable_fst).inter ((hb.preimage h.measurable).inter (hs.preimage measurable_snd))

/-- Bound the double integral on a set of large conjugating elements by the
uniform elliptic box estimate. -/
theorem measure_cutoffPairs_le (T : ℝ) {s : Set G} (hs : MeasurableSet s) {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ∀ y ∈ s, Real.exp |T| ^ 2 ≤ ε ^ 2 * cartanRadius y) :
    μ (cutoffPairs T s) ≤ dg (ellipticBox (Real.exp |T|) ε) * dg s := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have := rightInvariant_group dg
  rw [Measure.prod_apply_symm (measurableSet_cutoffPairs T hs), ← setLIntegral_const,
    ← lintegral_indicator hs]
  apply lintegral_mono
  intro y
  change dg.restrict (ellipticSet F) ((fun x => (x,y)) ⁻¹' cutoffPairs T s) ≤ _
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem hy, Measure.restrict_apply' measurableSet_ellipticSet]
    obtain ⟨k, _, hk⟩ := ellipticBox_section y (Real.one_le_exp (abs_nonneg T)) hε (hr y hy)
    rw [← measure_preimage_mul_right dg k (ellipticBox (Real.exp |T|) ε),
      ← measure_preimage_mul dg k⁻¹ ((fun x => x * k) ⁻¹' ellipticBox (Real.exp |T|) ε)]
    exact measure_mono fun x hx => hk x hx.2 ((mem_truncationSet_iff_radius T _).mp hx.1.1)
      ((mem_truncationSet_iff_radius T _).mp hx.1.2.1)
  · have he : (fun x => (x,y)) ⁻¹' cutoffPairs T s = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hx => hy hx.2.2
    rw [he, measure_empty]
    exact bot_le

omit [IsUltrametricDist F] [MeasurableSpace G] [BorelSpace G] in
private theorem scale_cancel (b : F) (hb : b ≠ 0) (m n : ℕ) :
    ENNReal.ofReal (normalizedAbs F ((b^(n+1))^4)) *
      ENNReal.ofReal (normalizedAbs F (((b^(m+2*(n+2)))⁻¹)^2)) =
      ENNReal.ofReal (normalizedAbs F (((b^(m+2))⁻¹)^2)) := by
  rw [← ENNReal.ofReal_mul (normalizedAbs_nonneg _), ← normalizedAbs_mul,
    show m + 2 * (n + 2) = m + 2 + (n+1)*2 by omega,
    pow_add b (m+2), pow_mul b (n+1)]
  field_simp

private def shellFactor (m n : ℕ) : ℝ :=
  (2 * ((m + 2 * (n+2) : ℕ) : ℝ) + 1) * (2 * (1/2 : ℝ)^n)

private theorem summable_shellFactor (m : ℕ) : Summable (shellFactor m) := by
  have half : ‖(1/2 : ℝ)‖ < 1 := by norm_num
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 half).mul_left (8 : ℝ)
  have h₂ := (summable_geometric_of_norm_lt_one half).mul_left (4 * (m : ℝ) + 18)
  apply (h₁.add h₂).congr
  intro n
  unfold shellFactor
  push_cast
  ring

variable (π : Uniformizer F)

private def layer (m n : ℕ) : Set G :=
  π.cartanBall (m+2*(n+2)) \ π.cartanBall (m+2*(n+1))

omit [LocallyCompactSpace F] [MeasurableSpace G] [BorelSpace G] in
private theorem layer_large {T : ℝ} {m : ℕ} (hm : Real.exp |T| ^ 2 ≤ (‖(π.val : F)‖ ^ m)⁻¹)
    (n : ℕ) (y : G) (hy : y ∈ layer π m n) :
    Real.exp |T| ^ 2 ≤ (‖(π.val : F)‖ ^ (n+1)) ^ 2 * cartanRadius y := by
  have h := hy.2
  rw [π.mem_cartanBall, not_le, pow_add, mul_comm 2 (n+1), pow_mul] at h
  have hp : 0 < ‖(π.val : F)‖ := norm_pos_iff.mpr π.val.ne_zero
  apply hm.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h.le (sq_nonneg _))
  rw [mul_inv, ← mul_assoc, mul_comm _ ((‖(π.val : F)‖ ^ m)⁻¹), mul_assoc,
    mul_inv_cancel₀ (by positivity), mul_one]

private theorem measure_layer_le (T : ℝ) {m : ℕ}
    (hm : Real.exp |T| ^ 2 ≤ (‖(π.val : F)‖ ^ m)⁻¹) (n : ℕ) :
    μ (cutoffPairs T (layer π m n)) ≤
      (dg (B T) * dg (integral F) * ENNReal.ofReal (normalizedAbs F ((((π.val : F)^(m+2))⁻¹)^2))) *
        ENNReal.ofReal (shellFactor m n) := by
  have hs : MeasurableSet (layer π m n) :=
    (π.isCompact_cartanBall _).measurableSet.diff (π.isCompact_cartanBall _).measurableSet
  have h₁ := measure_ellipticBox_le dg T (norm_pos_iff.mpr π.val.ne_zero) π.lt_one n
  have h₂ : dg (layer π m n) ≤ dg (π.cartanBall (m+2*(n+2))) := measure_mono Set.sdiff_subset
  apply le_trans (measure_cutoffPairs_le dg T hs (by positivity) (layer_large π hm n))
  apply le_trans (mul_le_mul' h₁ (h₂.trans (π.measure_cartanBall_le dg _)))
  apply le_of_eq
  conv_rhs =>
    rw [← scale_cancel (π.val : F) π.val.ne_zero m n, shellFactor, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity)]
  norm_num only [ENNReal.ofReal_one, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  ac_rfl

omit [IsUltrametricDist F] [LocallyCompactSpace F] [MeasurableSpace G] [BorelSpace G] in
private theorem exists_level (r : ℝ) : ∃ m : ℕ, r ≤ (‖(π.val : F)‖ ^ m)⁻¹ := by
  have h := one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr π.val.ne_zero, π.lt_one⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt r h
  exact ⟨m, by rw [← inv_pow]; exact hm.le⟩

omit [LocallyCompactSpace F] [MeasurableSpace G] [BorelSpace G] in
private theorem layer_cover (m : ℕ) (y : G) :
    y ∈ π.cartanBall (m+2) ∨ ∃ n : ℕ, y ∈ layer π m n := by
  classical
  have he : ∃ j : ℕ, y ∈ π.cartanBall (m+2*(j+1)) := by
    obtain ⟨j, hj⟩ := exists_level π (cartanRadius y)
    refine ⟨j, (π.mem_cartanBall _ _).mpr (hj.trans ?_)⟩
    rw [← inv_pow, ← inv_pow]
    exact pow_le_pow_right₀ (one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr π.val.ne_zero, π.lt_one⟩).le
      (by omega)
  have h := Nat.find_spec he
  have h' (n : ℕ) := Nat.find_min he (m := n)
  cases hn : Nat.find he with
  | zero =>
    rw [hn] at h
    left
    simpa using h
  | succ n =>
    rw [hn] at h h'
    exact Or.inr ⟨n, h, h' n (Nat.lt_succ_self n)⟩

/-- Finite volume of the pairs meeting both cutoffs over the elliptic locus. -/
theorem measure_cutoffPairs_lt_top (T : ℝ) : μ (cutoffPairs T Set.univ) < ∞ := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  obtain ⟨ϖ⟩ := nonempty_uniformizer F
  obtain ⟨m, hm⟩ := exists_level ϖ (Real.exp |T| ^ 2)
  have hs : cutoffPairs (F := F) T Set.univ ⊆
      (B T ×ˢ ϖ.cartanBall (m+2)) ∪ ⋃ n, cutoffPairs T (layer ϖ m n) := by
    intro p hp
    rcases layer_cover ϖ m p.2 with h | ⟨n, hn⟩
    · exact Or.inl ⟨hp.1, h⟩
    · exact Or.inr (Set.mem_iUnion.mpr ⟨n, hp.1, hp.2.1, hn⟩)
  refine lt_of_le_of_lt (measure_mono hs) (measure_union_lt_top ?_ ?_)
  · rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (lt_of_le_of_lt (Measure.restrict_le_self _)
      (isCompact_truncationSet T).measure_lt_top) (ϖ.isCompact_cartanBall _).measure_lt_top
  · apply lt_of_le_of_lt (measure_iUnion_le _)
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum (measure_layer_le dg ϖ T hm))
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (isCompact_truncationSet T).measure_lt_top isCompact_integral.measure_lt_top)
      ENNReal.ofReal_lt_top) (summable_shellFactor m).tsum_ofReal_lt_top

/-- Absolute convergence for two identical Cartan ball tests on the elliptic locus. -/
theorem integrable_elliptic_cutoff (T : ℝ) :
    Integrable (ellipticDensity ((truncationData F).truncation T) ((truncationData F).truncation T))
      μ := by
  have h := (integrable_indicator_iff (measurableSet_cutoffPairs T (F := F) MeasurableSet.univ)).mpr
    (integrableOn_const (C := (1 : ℂ)) (measure_cutoffPairs_lt_top dg T).ne)
  convert h using 1
  funext p
  by_cases h₁ : p.1 ∈ B T <;> by_cases h₂ : p.2⁻¹ * p.1 * p.2 ∈ B T <;>
    simp [ellipticDensity, TruncationData.truncation_apply, cutoffPairs, Set.indicator, h₁, h₂]

/-- Both positive estimates for the slice quotient. -/
theorem cartanBoundsFamily : CartanBoundsFamily.{u} := by
  intro K _ _ _ _ _ _ g _ t _ ℓ ht hℓ _ T
  exact ⟨integrable_elliptic_cutoff g T, integrable_splitBallDensity g t ht hℓ T⟩

/-- All convergence clauses follow assuming uniqueness of the selected constant term. -/
theorem convergence_of_uniqueConstantTerm (hu : UniqueConstantTermStatement.{0,0}) :
    SLTwoConvergenceStatement.{u} :=
  convergence_of_cartanBounds hu cartanBoundsFamily

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
