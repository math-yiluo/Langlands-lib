import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoVolumeWeight

/-! # Lattice and volume weights for the split diagonal torus of `SL₂`

Arthur, *A local trace formula* (1991), (3.8), (6.5)–(6.6) and (12.1).
Counting the endpoints in the signed lattice weight gives the extra unit in
`ṽ = 1 - v` for the measure assigning covolume one to the height lattice. -/

noncomputable section
set_option autoImplicit false
open Matrix MeasureTheory Filter
open scoped Classical

universe u
namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

section Lattice

variable {Λ : AddSubgroup ℝ} {ℓ : ℝ}

private theorem lattice_sum (hℓ : 0 < ℓ) (hΛ : Λ = AddSubgroup.zmultiples ℓ)
    (f : ℝ → ℂ) (s : Finset ℤ) (c : ℂ)
    (hf : ∀ n : ℤ, f (n * ℓ) = if n ∈ s then c else 0) :
    (∑ᶠ X : Λ, f X) = s.card * c := by
  let e : ℤ ↪ Λ :=
    ⟨fun n => ⟨n * ℓ, by rw [hΛ]; exact AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by rw [zsmul_eq_mul]⟩⟩,
      fun m n h => by
        have he : (m : ℝ) * ℓ = n * ℓ := congrArg Subtype.val h
        exact_mod_cast mul_right_cancel₀ hℓ.ne' he⟩
  rw [finsum_eq_sum_of_support_subset _ (s := s.map e) ?_, Finset.sum_map]
  · calc
      _ = ∑ _n ∈ s, c := Finset.sum_congr rfl fun n hn => (hf n).trans (ite_eq_left hn)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · rintro ⟨X, hX⟩ h
    rw [hΛ] at hX
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hX
    refine Finset.mem_map.mpr ⟨n, ?_, Subtype.ext (by change (n : ℝ) * ℓ = n • ℓ; rw [zsmul_eq_mul])⟩
    by_contra hn
    exact h (show f (n • ℓ) = 0 by rw [zsmul_eq_mul, hf, ite_eq_right hn])

/-- The signed count is `b - a + 1` in lattice coordinates, even for reversed endpoints. -/
theorem sigma_lattice_sum (hℓ : 0 < ℓ) (hΛ : Λ = AddSubgroup.zmultiples ℓ) (a b : ℤ) :
    (∑ᶠ X : Λ, (sigma (a * ℓ) (b * ℓ) X : ℂ)) = (b : ℂ) - a + 1 := by
  rcases le_or_gt a b with h | h
  · have hab : (a : ℝ) * ℓ ≤ b * ℓ := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hℓ.le
    refine (lattice_sum hℓ hΛ (fun X => (sigma (a * ℓ) (b * ℓ) X : ℂ))
      (Finset.Icc a b) 1 ?_).trans ?_
    · intro n
      simp [sigma_of_le hab, mul_le_mul_iff_left₀ hℓ]
    · rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
  · have hba : (b : ℝ) * ℓ < a * ℓ := mul_lt_mul_of_pos_right (by exact_mod_cast h) hℓ
    refine (lattice_sum hℓ hΛ (fun X => (sigma (a * ℓ) (b * ℓ) X : ℂ))
      (Finset.Ioo b a) (-1) ?_).trans ?_
    · intro n
      simp [sigma_of_lt hba, mul_lt_mul_iff_left₀ hℓ]
    · rw [Int.card_Ioo, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      ring

end Lattice

section Heights

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

omit [IsUltrametricDist F] in
private theorem log_norm_mem (y : F) : Real.log ‖y‖ ∈ lattice F := by
  by_cases hy : y = 0
  · simp [hy]
  · exact AddSubgroup.subset_closure ⟨Units.mk0 y hy, rfl⟩

omit [IsUltrametricDist F] in
private theorem log_rowNorm_mem (x : SpecialLinearGroup (Fin 2) F) (i : Fin 2) :
    Real.log (rowNorm F x i) ∈ lattice F := by
  unfold rowNorm
  rcases max_choice ‖(x : Matrix (Fin 2) (Fin 2) F) i 0‖ ‖(x : Matrix (Fin 2) (Fin 2) F) i 1‖
    with h | h <;> rw [h] <;> exact log_norm_mem _

omit [IsUltrametricDist F] in
theorem heightUpper_mem (x : SpecialLinearGroup (Fin 2) F) :
    heightUpper F x ∈ lattice F := (lattice F).neg_mem (log_rowNorm_mem x 1)

omit [IsUltrametricDist F] in
theorem heightLower_mem (x : SpecialLinearGroup (Fin 2) F) :
    heightLower F x ∈ lattice F := log_rowNorm_mem x 0

variable {ℓ : ℝ}

/-- Exact affine dependence on `|T|`, including both orientations of Arthur's segment. -/
theorem truncatedWeight_eq (hℓ : 0 < ℓ) (hΛ : lattice F = AddSubgroup.zmultiples ℓ)
    (x₁ x₂ : SpecialLinearGroup (Fin 2) F) (T : lattice F) :
    truncatedWeight F x₁ x₂ T = (2 / (ℓ : ℂ)) * |(T : ℝ)| +
      (1 - volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume) x₁ x₂) := by
  have hT : |(T : ℝ)| ∈ lattice F := by
    rcases le_total 0 (T : ℝ) with h | h
    · rw [abs_of_nonneg h]; exact T.property
    · rw [abs_of_nonpos h]; exact (lattice F).neg_mem T.property
  have ha : pointLower F x₁ x₂ T ∈ lattice F :=
    (lattice F).sub_mem ((lattice F).add_mem ((lattice F).neg_mem hT) (heightLower_mem x₁))
      (heightUpper_mem x₂)
  have hb : pointUpper F x₁ x₂ T ∈ lattice F :=
    (lattice F).sub_mem ((lattice F).add_mem hT (heightUpper_mem x₁)) (heightLower_mem x₂)
  simp only [hΛ] at ha hb
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  obtain ⟨b, hb⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
  rw [zsmul_eq_mul] at ha hb
  rw [truncatedWeight, ← ha, ← hb, sigma_lattice_sum hℓ hΛ,
    volumeWeight_smul_volume (inv_nonneg.mpr hℓ.le)]
  have he : (b : ℂ) * ℓ - (a : ℂ) * ℓ =
      ((pointUpper F x₁ x₂ T - pointLower F x₁ x₂ T : ℝ) : ℂ) := by
    rw [← hb, ← ha]; push_cast; rfl
  unfold pointUpper pointLower at he
  push_cast at he ⊢
  have hn : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  field_simp
  linear_combination he

end Heights

section Constant

open Langlands.Archimedean
open scoped Topology

/-- The affine polynomial on the height lattice with only the trivial frequency. -/
def affineWeight (Λ : AddSubgroup ℝ) (a b : ℂ) : ExpPolynomial Λ where
  coeff := Finsupp.single 1 (fun T : ℝ => a * T + b)
  finiteOrder := by
    intro χ hχ
    by_cases h : χ = 1
    · subst χ; exact ⟨1, by decide, by simp⟩
    · simp [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne h] at hχ
  polynomial := by
    intro χ
    by_cases h : χ = 1
    · subst χ
      rw [Finsupp.single_eq_same]
      exact (realCoordinatePolynomials ℝ).add_mem
        ((realCoordinatePolynomials ℝ).smul_mem (realLinear_mem_realCoordinatePolynomials
          (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) a) ((realCoordinatePolynomials ℝ).algebraMap_mem b)
    · rw [Finsupp.single_eq_of_ne h]; exact zero_mem _

@[simp] theorem affineWeight_eval {Λ : AddSubgroup ℝ} (a b : ℂ) (T : Λ) :
    (affineWeight Λ a b).eval T = a * (T : ℝ) + b := by
  simp [affineWeight, ExpPolynomial.eval, Finsupp.sum_single_index]

@[simp] theorem affineWeight_constantTerm (Λ : AddSubgroup ℝ) (a b : ℂ) :
    (affineWeight Λ a b).constantTerm = b := by
  simp [affineWeight, ExpPolynomial.constantTerm]

variable {F : Type u} [NormedField F] [IsUltrametricDist F] {ℓ : ℝ}

/-- The signed lattice weight has constant coefficient `1 - v` in the positive chamber. -/
theorem truncatedWeight_hasConstantTerm (hℓ : 0 < ℓ)
    (hΛ : lattice F = AddSubgroup.zmultiples ℓ) (x₁ x₂ : SpecialLinearGroup (Fin 2) F) :
    HasConstantTerm (lattice F) (regionFilter (lattice F) root 1)
      (fun T => truncatedWeight F x₁ x₂ T)
      (1 - volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume) x₁ x₂) := by
  refine ⟨affineWeight (lattice F) (2 / ℓ) (1 - volumeWeight F
    (ENNReal.ofReal ℓ⁻¹ • volume) x₁ x₂), ?_, affineWeight_constantTerm ..⟩
  apply tendsto_const_nhds.congr'
  rw [EventuallyEq, regionFilter, eventually_inf_principal]
  refine Eventually.of_forall fun T hT => ?_
  have h : ‖(T : ℝ)‖ ≤ 2 * (T : ℝ) := by simpa [root] using hT ()
  have hn : 0 ≤ (T : ℝ) := by linarith [norm_nonneg (T : ℝ)]
  simp [truncatedWeight_eq hℓ hΛ, abs_of_nonneg hn]

/-- The constant-term and volume conventions differ by the endpoint contribution. -/
theorem constantWeight_eq (hℓ : 0 < ℓ) (hΛ : lattice F = AddSubgroup.zmultiples ℓ)
    (hU : UniqueConstantTerm (lattice F) (regionFilter (lattice F) root 1))
    (x₁ x₂ : SpecialLinearGroup (Fin 2) F) :
    constantWeight F x₁ x₂ = 1 - volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume) x₁ x₂ :=
  constantTerm_eq hU (truncatedWeight_hasConstantTerm hℓ hΛ x₁ x₂)

end Constant

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
