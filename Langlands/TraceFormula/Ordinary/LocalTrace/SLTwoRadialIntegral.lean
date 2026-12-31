import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoMixedElliptic
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSplitMass

/-! # Summing the geometric bounds over Cartan levels -/

noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] (π : Uniformizer F)
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "p" => (π.val : F)
local notation "Q" => (G ⧸ diagonal F)

open Classical in
/-- The index of the first integral Cartan ball containing the point. -/
def cartanLevel (x : G) : ℕ := Nat.find (π.exists_mem_cartanBall x)

theorem mem_cartanLevel (x : G) : x ∈ π.cartanBall (π.cartanLevel x) := by
  classical
  exact Nat.find_spec (π.exists_mem_cartanBall x)

theorem cartanLevel_le {x : G} {n : ℕ} : π.cartanLevel x ≤ n ↔ x ∈ π.cartanBall n := by
  classical
  exact ⟨fun h => π.cartanBall_mono h (π.mem_cartanLevel x),
    fun h => Nat.find_min' (π.exists_mem_cartanBall x) h⟩

variable [LocallyCompactSpace F]

/-- The reciprocal of the field growth scale with an extra polynomial decay. -/
def radialCoeff (r n : ℕ) : ℝ := normalizedAbs F (p^n) * (1 / ((n : ℝ) + 1)^r)

/-- The radial majorant of order `r` on the group. -/
def radialDecay (r : ℕ) (x : G) : ℝ := π.radialCoeff r (π.cartanLevel x)

omit [IsUltrametricDist F] in
theorem radialCoeff_nonneg (r n : ℕ) : 0 ≤ π.radialCoeff r n :=
  mul_nonneg (normalizedAbs_nonneg _) (by positivity)

theorem radialDecay_nonneg (r : ℕ) (x : G) : 0 ≤ π.radialDecay r x := π.radialCoeff_nonneg _ _

private def invSquare (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)^2

private theorem summable_invSquare : Summable invSquare := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  exact h.congr fun i => by simp [invSquare]

omit [IsUltrametricDist F] in
private theorem radialCoeff_cancel (d n : ℕ) :
    ENNReal.ofReal (π.radialCoeff (d+2) n) * (((n+1 : ℕ) : ℝ≥0∞)^d * haarScale (p^n)⁻¹) =
      ENNReal.ofReal (invSquare n) := by
  rw [radialCoeff, ENNReal.ofReal_mul (normalizedAbs_nonneg _)]
  have hs : ENNReal.ofReal (normalizedAbs F (p^n)) * haarScale (p^n)⁻¹ = 1 := by
    change haarScale (p^n) * _ = _
    rw [← haarScale_mul, mul_inv_cancel₀ (pow_ne_zero n π.val.ne_zero)]
    simpa using haarScale_unit (1 : Fˣ)
  rw [show ((n+1 : ℕ) : ℝ≥0∞)^d = ENNReal.ofReal (((n : ℝ)+1)^d) by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]; push_cast; rfl]
  rw [mul_comm _ (haarScale (p^n)⁻¹), mul_mul_mul_comm, hs, one_mul, ← ENNReal.ofReal_mul (by positivity)]
  unfold invSquare
  rw [pow_add]
  congr 1
  field_simp

omit [IsUltrametricDist F] in
private theorem coeff_pair_le (d n m : ℕ) (C : ℝ≥0∞) :
    (ENNReal.ofReal (π.radialCoeff (d+2) n) * ENNReal.ofReal (π.radialCoeff (d+2) m)) *
        (C * ((n+m+1 : ℕ) : ℝ≥0∞)^d * haarScale (p^n)⁻¹ * haarScale (p^m)⁻¹) ≤
      C * (ENNReal.ofReal (invSquare n) * ENNReal.ofReal (invSquare m)) := by
  have h : ((n+m+1 : ℕ) : ℝ≥0∞)^d ≤ ((n+1 : ℕ) : ℝ≥0∞)^d * ((m+1 : ℕ) : ℝ≥0∞)^d := by
    rw [← mul_pow]
    apply pow_le_pow_left'
    exact_mod_cast (show n+m+1 ≤ (n+1)*(m+1) by nlinarith)
  apply le_trans (mul_le_mul_right (mul_le_mul_left (mul_le_mul_left (mul_le_mul_right h C) _) _) _)
  rw [← π.radialCoeff_cancel d n, ← π.radialCoeff_cancel d m]
  exact le_of_eq (by ac_rfl)

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]

theorem measurable_cartanLevel : Measurable π.cartanLevel := by
  classical
  exact measurable_find π.exists_mem_cartanBall fun k => (π.isCompact_cartanBall k).measurableSet

theorem measurable_radialDecay (r : ℕ) : Measurable (π.radialDecay r) :=
  (measurable_of_countable (π.radialCoeff r)).comp π.measurable_cartanLevel

/-- Integrating against any two-radius bound of degree `d` costs `d+2`
powers of polynomial decay per test. -/
theorem integrable_radialDecay {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {x y : X → G} (hx : Measurable x) (hy : Measurable y) (d : ℕ)
    (h : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n m : ℕ,
      ν {z | x z ∈ π.cartanBall n ∧ y z ∈ π.cartanBall m} ≤
      C * ((n+m+1 : ℕ) : ℝ≥0∞)^d * haarScale (p^n)⁻¹ * haarScale (p^m)⁻¹) :
    Integrable (fun z => π.radialDecay (d+2) (x z) * π.radialDecay (d+2) (y z)) ν := by
  let a := π.radialCoeff (d+2)
  let b (i : ℕ × ℕ) := ENNReal.ofReal (a i.1) * ENNReal.ofReal (a i.2)
  let f (z : X) := (π.cartanLevel (x z), π.cartanLevel (y z))
  have hf : Measurable f := (π.measurable_cartanLevel.comp hx).prodMk (π.measurable_cartanLevel.comp hy)
  have hm := π.measurable_radialDecay (d+2)
  refine ⟨((hm.comp hx).mul (hm.comp hy)).aestronglyMeasurable, ?_⟩
  obtain ⟨C,hC,h⟩ := h
  have hb (z : X) : ‖π.radialDecay (d+2) (x z) * π.radialDecay (d+2) (y z)‖ₑ = b (f z) := by
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (π.radialDecay_nonneg _ _)
      (π.radialDecay_nonneg _ _)), ENNReal.ofReal_mul (π.radialDecay_nonneg _ _)]
    rfl
  unfold HasFiniteIntegral
  simp only [hb]
  rw [← lintegral_map (measurable_of_countable b) hf, lintegral_countable']
  have hterm (i : ℕ × ℕ) : b i * ν.map f {i} ≤ C *
      (ENNReal.ofReal (invSquare i.1) * ENNReal.ofReal (invSquare i.2)) := by
    rw [Measure.map_apply hf (measurableSet_singleton i)]
    have hs : f ⁻¹' {i} ⊆ {z | x z ∈ π.cartanBall i.1 ∧ y z ∈ π.cartanBall i.2} := by
      intro z hz
      change f z = i at hz
      rw [← hz]
      exact ⟨π.mem_cartanLevel _, π.mem_cartanLevel _⟩
    exact (mul_le_mul_right ((measure_mono hs).trans (h _ _)) _).trans (π.coeff_pair_le d _ _ C)
  apply lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod']
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  have ht := summable_invSquare.tsum_ofReal_lt_top
  exact ENNReal.mul_lt_top hC.lt_top (ENNReal.mul_lt_top ht ht)

variable (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)

include ht in
/-- The elliptic integral admits a radial majorant of order five. -/
theorem integrable_elliptic_radial :
    Integrable (fun z : G × G => π.radialDecay 5 z.1 * π.radialDecay 5 (z.2⁻¹ * z.1 * z.2))
      ((dg.restrict (ellipticSet F)).prod dg) := by
  have := secondCountable_group (F := F)
  have h : Continuous (fun z : G × G => z.2⁻¹ * z.1 * z.2) := by fun_prop
  exact π.integrable_radialDecay measurable_fst h.measurable 3 (π.measure_cartanPairs_bound dg dt ht)

include ht in
/-- With the Weil quotient measure, order four suffices for both split terms. -/
theorem integrable_split_radial (dq : Measure Q) (hw : IsWeilQuotient F dg dt dq)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Integrable (fun z : diagonal F × Q × Q =>
      π.radialDecay 4 (splitConjugacy (z.1,z.2.1)) * π.radialDecay 4 (splitConjugacy (z.1,z.2.2)))
      (splitMass dt dq ℓ) := by
  rw [eq_sliceMeasure dg dt dq ht hw]
  have h₁ : Measurable (fun z : diagonal F × Q × Q => splitConjugacy (z.1,z.2.1)) :=
    measurable_splitConjugacy.comp (measurable_fst.prodMk measurable_snd.fst)
  have h₂ : Measurable (fun z : diagonal F × Q × Q => splitConjugacy (z.1,z.2.2)) :=
    measurable_splitConjugacy.comp (measurable_fst.prodMk measurable_snd.snd)
  exact π.integrable_radialDecay h₁ h₂ 2 (π.splitMass_bound dg dt ht hℓ)

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
