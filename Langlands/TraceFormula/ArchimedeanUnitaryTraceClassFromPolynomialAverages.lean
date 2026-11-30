import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassReduction
import Langlands.Analysis.HilbertSchmidtFiniteRankSeriesProof
import Mathlib.Analysis.PSeries

/-! # Trace class from quantitative compact polynomial smoothing -/

noncomputable section

open Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.TraceFormula.ArchimedeanUnitary

open Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.Analysis.OperatorIdeals

universe uF uE

variable {F : Type uF} [Field F] [NumberField F] {n : ℕ}
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace (standardInfiniteCompact F n)] [BorelSpace (standardInfiniteCompact F n)]
  [MeasurableSpace (InfiniteAdelicGL F n)] [BorelSpace (InfiniteAdelicGL F n)]
  (ν : Measure (standardInfiniteCompact F n)) [ν.IsHaarMeasure]
  (μ : Measure (InfiniteAdelicGL F n)) [μ.IsHaarMeasure]
  (π : InfiniteAdelicGL F n →* (E →L[ℂ] E)) (hπ : IsUnitaryRepresentation π)

local notation "P" => MvPolynomial (Fin (Module.finrank ℝ (ArchimedeanMatrix F n))) ℂ

/-- A smooth integrated kernel admits rapidly convergent approximations by compact
polynomial averages, with degrees growing at most linearly. -/
def HasRapidCompactPolynomialApproximation (f : SmoothCompactKernel F n) : Prop :=
  ∀ q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ L : ℕ, ∃ p : ℕ → P,
    (∀ m, (p m).totalDegree ≤ L * m) ∧
    ∀ m, ‖integratedKernel μ π hπ f -
      (compactPolynomialAverage ν π hπ.1 (p m)).comp (integratedKernel μ π hπ f)‖ ≤
        C / ((m : ℝ) + 1) ^ q

omit [MeasurableSpace (InfiniteAdelicGL F n)] [BorelSpace (InfiniteAdelicGL F n)] in
private theorem compactPolynomialAverage_sub (p q : P) :
    compactPolynomialAverage ν π hπ.1 (p - q) =
      compactPolynomialAverage ν π hπ.1 p - compactPolynomialAverage ν π hπ.1 q := by
  let : SecondCountableTopology (InfiniteAdelicGL F n) := infiniteGL_secondCountableTopology F n
  let : SecondCountableTopology (standardInfiniteCompact F n) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  ext x
  simp only [compactPolynomialAverage_apply, sub_apply,
    compactCoordinatePolynomial, map_sub, ContinuousMap.sub_apply, sub_smul]
  apply integral_sub
  all_goals
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply Continuous.smul (ContinuousMap.continuous _)
    exact hπ.1.comp (continuous_subtype_val.prodMk continuous_const)

omit [CompleteSpace E] in
private theorem finiteRank_comp_le (R T : E →L[ℂ] E)
    (hR : FiniteDimensional ℂ R.toLinearMap.range) :
    FiniteDimensional ℂ (R.comp T).toLinearMap.range ∧
      Module.finrank ℂ (R.comp T).toLinearMap.range ≤ Module.finrank ℂ R.toLinearMap.range := by
  let : FiniteDimensional ℂ R.toLinearMap.range := hR
  have hle : (R.comp T).toLinearMap.range ≤ R.toLinearMap.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨T x, rfl⟩
  exact ⟨Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle),
    Submodule.finrank_mono hle⟩

private theorem hilbertSchmidt_of_finiteRank (T : E →L[ℂ] E)
    (hT : FiniteDimensional ℂ T.toLinearMap.range) : IsHilbertSchmidt T := by
  refine hilbertSchmidtFiniteRankSeries E Unit (fun _ => T) T (fun _ => hT)
    Summable.of_finite ?_
  have h : HasSum (fun _ : Unit => T) (∑ _ : Unit, T) := hasSum_fintype _
  rwa [Fintype.sum_unique] at h

private theorem summable_inv_succ_sq : Summable fun m : ℕ => (((m : ℝ) + 1) ^ 2)⁻¹ := by
  have h := (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
  have h' : Summable (fun m : ℕ => ((((m + 1 : ℕ) : ℝ)) ^ 2)⁻¹) :=
    h.comp_injective Nat.succ_injective
  simpa only [Nat.cast_succ] using h'

/-- A polynomial rank bound and rapid approximations force Hilbert–Schmidt smoothing. -/
theorem integratedKernel_isHilbertSchmidt_of_polynomialApproximation
    (hRank : HasCompactPolynomialRankBound ν π hπ.1) (f : SmoothCompactKernel F n)
    (hApprox : HasRapidCompactPolynomialApproximation ν μ π hπ f) :
    IsHilbertSchmidt (integratedKernel μ π hπ f) := by
  obtain ⟨B, d, hB⟩ := hRank
  obtain ⟨C, hC, L, p, hp, herror⟩ := hApprox (d + 2)
  let A := integratedKernel μ π hπ f
  let R (m : ℕ) := (compactPolynomialAverage ν π hπ.1 (p m)).comp A
  let D (m : ℕ) := R (m + 1) - R m
  have hR0 : IsHilbertSchmidt (R 0) :=
    hilbertSchmidt_of_finiteRank _ (finiteRank_comp_le _ _ (hB (p 0)).1).1
  have hdegree (m : ℕ) : (p (m + 1) - p m).totalDegree + 1 ≤ (L + 1) * (m + 1) := by
    rw [sub_eq_add_neg]
    have h := MvPolynomial.totalDegree_add (p (m + 1)) (-p m)
    rw [MvPolynomial.totalDegree_neg] at h
    have hmax : max (p (m + 1)).totalDegree (p m).totalDegree ≤ L * (m + 1) :=
      max_le (hp _) ((hp _).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    have := h.trans hmax
    rw [Nat.add_mul, one_mul]
    omega
  have hD_comp (m : ℕ) : D m = (compactPolynomialAverage ν π hπ.1 (p (m + 1) - p m)).comp A := by
    dsimp only [D, R]
    rw [compactPolynomialAverage_sub ν π hπ, ContinuousLinearMap.sub_comp]
  have hD (m : ℕ) : FiniteDimensional ℂ (D m).toLinearMap.range ∧
      Module.finrank ℂ (D m).toLinearMap.range ≤ B * ((L + 1) * (m + 1)) ^ d := by
    rw [hD_comp]
    obtain ⟨hfinite, hdim⟩ := hB (p (m + 1) - p m)
    obtain ⟨hf, hle⟩ := finiteRank_comp_le _ A hfinite
    exact ⟨hf, hle.trans (hdim.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hdegree m) _)))⟩
  have hpow (m : ℕ) : 0 < ((m : ℝ) + 1) ^ (d + 2) := by positivity
  have herror_next (m : ℕ) : C / (((m + 1 : ℕ) : ℝ) + 1) ^ (d + 2) ≤
      C / ((m : ℝ) + 1) ^ (d + 2) := by
    apply div_le_div_of_nonneg_left hC (hpow m)
    exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
  have hDnorm (m : ℕ) : ‖D m‖ ≤ (2 * C) / ((m : ℝ) + 1) ^ (d + 2) := by
    have he : D m = (A - R m) - (A - R (m + 1)) := by dsimp [D]; abel
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    calc
      ‖A - R m‖ + ‖A - R (m + 1)‖ ≤ C / ((m : ℝ) + 1) ^ (d + 2) +
          C / ((m : ℝ) + 1) ^ (d + 2) := add_le_add (herror m) ((herror _).trans (herror_next m))
      _ = _ := by ring
  have hquad (m : ℕ) : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ (d + 2) :=
    pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg m)) (by omega)
  have hs (c : ℝ) : Summable fun m : ℕ => c / ((m : ℝ) + 1) ^ 2 := by
    simpa only [div_eq_mul_inv] using summable_inv_succ_sq.mul_left c
  have hDn : Summable fun m => ‖D m‖ := (hs (2 * C)).of_nonneg_of_le (fun _ => norm_nonneg _)
    fun m => (hDnorm m).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (hquad m))
  let C₁ : ℝ := (B : ℝ) * ((L : ℝ) + 1) ^ d + 1
  have hr (m : ℕ) : Real.sqrt (Module.finrank ℂ (D m).toLinearMap.range) ≤
      C₁ * ((m : ℝ) + 1) ^ d := by
    let z : ℝ := Module.finrank ℂ (D m).toLinearMap.range
    have hz : 0 ≤ z := by positivity
    have hsqrt : Real.sqrt z ≤ z + 1 := by
      nlinarith [Real.sq_sqrt hz, Real.sqrt_nonneg z, sq_nonneg (Real.sqrt z - 1)]
    have hdim : z ≤ (B : ℝ) * (((L : ℝ) + 1) * ((m : ℝ) + 1)) ^ d := by
      dsimp [z]
      exact_mod_cast (hD m).2
    calc
      Real.sqrt z ≤ z + 1 := hsqrt
      _ ≤ C₁ * ((m : ℝ) + 1) ^ d := by
        dsimp [C₁]
        rw [mul_pow] at hdim
        have h₁ : 1 ≤ ((m : ℝ) + 1) ^ d := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg m))
        nlinarith
  have hweighted : Summable fun m => Real.sqrt (Module.finrank ℂ (D m).toLinearMap.range) * ‖D m‖ := by
    refine (hs (C₁ * (2 * C))).of_nonneg_of_le (fun _ => by positivity) fun m => ?_
    calc
      Real.sqrt (Module.finrank ℂ (D m).toLinearMap.range) * ‖D m‖ ≤
          (C₁ * ((m : ℝ) + 1) ^ d) * ((2 * C) / ((m : ℝ) + 1) ^ (d + 2)) :=
        mul_le_mul (hr m) (hDnorm m) (norm_nonneg _) (by dsimp [C₁]; positivity)
      _ = _ := by rw [pow_add]; field_simp
  have hlimit : Tendsto R atTop (𝓝 A) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (hs C).tendsto_atTop_zero
    rw [norm_sub_rev]
    exact (herror m).trans (div_le_div_of_nonneg_left hC (by positivity) (hquad m))
  have hsum : HasSum D (A - R 0) := by
    apply (hasSum_iff_tendsto_nat_of_summable_norm hDn).2
    have ht (m : ℕ) : ∑ i ∈ Finset.range m, D i = R m - R 0 := by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; dsimp [D]; abel
    simpa only [ht] using hlimit.sub tendsto_const_nhds
  have hS := hilbertSchmidtFiniteRankSeries E ℕ D (A - R 0) (fun m => (hD m).1) hweighted hsum
  simpa only [sub_add_cancel] using isHilbertSchmidt_add (A - R 0) (R 0) hS hR0

end Langlands.TraceFormula.ArchimedeanUnitary
