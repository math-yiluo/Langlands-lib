import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoCartanSchwartz
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Spherical

/-! # Iwasawa decomposition and the spherical weight for nonarchimedean SL₂ -/

noncomputable section

open Matrix MeasureTheory Metric Langlands.HarishChandraSchwartz
open scoped NNReal ENNReal Pointwise

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F]
local notation "G" => SpecialLinearGroup (Fin 2) F

/-- The standard upper triangular subgroup. -/
def upperBorel (F : Type*) [NontriviallyNormedField F] : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {p | p.val 1 0 = 0}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    simp [adjugate_fin_two, ha]

theorem upperBorel_det (p : upperBorel F) : p.val.val 0 0 * p.val.val 1 1 = 1 := by
  have hd := p.val.property
  have hp : p.val.val 1 0 = 0 := p.property
  rw [det_fin_two, hp, mul_zero, sub_zero] at hd
  exact hd

/-- The first diagonal entry of the Borel as a unit. -/
def upperEntry (F : Type*) [NontriviallyNormedField F] : upperBorel F →* Fˣ where
  toFun p := ⟨p.val.val 0 0, p.val.val 1 1, upperBorel_det p, (mul_comm _ _).trans (upperBorel_det p)⟩
  map_one' := Units.ext (by change (1 : SpecialLinearGroup (Fin 2) F).val 0 0 = 1; simp)
  map_mul' p q := by
    apply Units.ext
    change (p.val * q.val).val 0 0 = p.val.val 0 0 * q.val.val 0 0
    have hq : q.val.val 1 0 = 0 := q.property
    simp [Matrix.mul_apply, Fin.sum_univ_two,hq]

section Decomposition

variable [IsUltrametricDist F]

theorem columnSwap_mem_integral : columnSwap F ∈ integral F := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [columnSwap]

/-- Pivot in the bottom row and clear its first entry by an integral column operation. -/
theorem upperIwasawa : IsIwasawaPair (upperBorel F) (integral F) := by
  intro g
  have hp : ∃ k ∈ integral F, ‖(g * k).val 1 0‖ ≤ ‖(g * k).val 1 1‖ := by
    rcases le_total ‖g.val 1 0‖ ‖g.val 1 1‖ with h|h
    · exact ⟨1, (integral F).one_mem, by simpa only [mul_one]⟩
    · refine ⟨columnSwap F, columnSwap_mem_integral, ?_⟩
      change ‖(g.val * (columnSwap F).val) 1 0‖ ≤ ‖(g.val * (columnSwap F).val) 1 1‖
      simpa [Matrix.mul_apply, Fin.sum_univ_two, columnSwap] using h
  obtain ⟨k,hk,h⟩ := hp
  let x := g * k
  have hd : x.val 1 1 ≠ 0 := by
    have hu := rowNorm_pos x 1
    rw [rowNorm, max_eq_right h] at hu
    exact norm_pos_iff.mp hu
  let t := -x.val 1 0 / x.val 1 1
  have ht : lowerShear t ∈ integral F := by
    rw [lowerShear_mem_integral, show t = -x.val 1 0 / x.val 1 1 from rfl,
      norm_div,norm_neg,div_le_one (norm_pos_iff.mpr hd)]
    exact h
  refine ⟨x * lowerShear t, ?_, (k * lowerShear t)⁻¹,
    (integral F).inv_mem ((integral F).mul_mem hk ht), by unfold x; group⟩
  change (x.val * (lowerShear t).val) 1 0 = 0
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp [lowerShear,t]
  field_simp
  ring

end Decomposition

variable [LocallyCompactSpace F]

theorem normalizedAbs_unit (a : Fˣ) : normalizedAbs F a = (distribHaarChar F a : ℝ) := by
  rw [normalizedAbs,dite_eq_right a.ne_zero,show Units.mk0 (a : F) a.ne_zero = a from Units.ext rfl]

theorem normalizedAbs_one : normalizedAbs F 1 = 1 := by simpa using normalizedAbs_unit (1 : Fˣ)

theorem normalizedAbs_pos {x : F} (hx : x ≠ 0) : 0 < normalizedAbs F x := by
  rw [← ENNReal.ofReal_pos]
  exact (haarScale_ne_zero hx).bot_lt

theorem normalizedAbs_inv (x : F) : normalizedAbs F x⁻¹ = (normalizedAbs F x)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx,normalizedAbs]
  exact eq_inv_of_mul_eq_one_right (by rw [← normalizedAbs_mul,mul_inv_cancel₀ hx,normalizedAbs_one])

theorem normalizedAbs_mono {x y : F} (h : ‖x‖ ≤ ‖y‖) : normalizedAbs F x ≤ normalizedAbs F y := by
  by_cases hx : x = 0
  · simpa [hx,normalizedAbs] using normalizedAbs_nonneg y
  have hy := norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le h)
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let μ : Measure F := Measure.addHaar
  let B := closedBall (0 : F) 1
  have hp : μ B ≠ 0 := (Measure.measure_pos_of_mem_nhds μ (closedBall_mem_nhds (0 : F) one_pos)).ne'
  have hf : μ B ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have he : (Units.mk0 x hx) • B ⊆ (Units.mk0 y hy) • B := by
    change x • closedBall (0 : F) 1 ⊆ y • closedBall (0 : F) 1
    rw [smul_unitClosedBall, smul_unitClosedBall]
    exact closedBall_subset_closedBall h
  simp only [normalizedAbs, dite_eq_right hx, dite_eq_right hy, NNReal.coe_le_coe]
  rw [← ENNReal.coe_le_coe, distribHaarChar_eq_div hp hf, distribHaarChar_eq_div hp hf]
  exact ENNReal.div_le_div_right (measure_mono he) _

/-- Scaling of the upper root group by the first diagonal entry squared. -/
def upperModulus (F : Type*) [NontriviallyNormedField F] [LocallyCompactSpace F] :
    upperBorel F →* ℝ≥0ˣ where
  toFun p := Units.mk0 ((distribHaarChar F (upperEntry F p))^2)
    (pow_ne_zero _ distribHaarChar_pos.ne')
  map_one' := Units.ext (by simp)
  map_mul' p q := Units.ext (by simp [mul_pow])

variable [IsUltrametricDist F]

theorem upperModulus_integral (p : upperBorel F) (hp : p.val ∈ integral F) :
    upperModulus F p = 1 := by
  have he : ‖p.val.val 0 0‖ = 1 := by
    refine le_antisymm (hp 0 0) ?_
    have hd := congrArg norm (upperBorel_det p)
    rw [norm_mul,norm_one] at hd
    exact hd.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (hp 1 1))
  have hn := normalizedAbs_eq_of_norm_eq (he.trans (norm_one (α := F)).symm)
  change normalizedAbs F (upperEntry F p) = _ at hn
  rw [normalizedAbs_unit, normalizedAbs_one] at hn
  apply Units.ext
  change distribHaarChar F (upperEntry F p) ^ 2 = 1
  rw [show distribHaarChar F (upperEntry F p) = 1 by exact_mod_cast hn, one_pow]

/-- Evaluate the Iwasawa weight from the norm of the bottom row. -/
theorem upperWeight_eq (g : G) {a : F} (ha : rowNorm F g 1 = ‖a‖) :
    iwasawaWeight upperIwasawa (upperModulus F) g = (normalizedAbs F a)⁻¹ := by
  obtain ⟨p,hp,k,hk,rfl⟩ := upperIwasawa g
  let b : upperBorel F := ⟨p,hp⟩
  have hd : p.val 1 1 = (p.val 0 0)⁻¹ := eq_inv_of_mul_eq_one_right (upperBorel_det b)
  have he : p.val 1 0 = 0 := hp
  rw [rowNorm_mul p hk, rowNorm, he, norm_zero, max_eq_right (norm_nonneg _), hd] at ha
  rw [iwasawaWeight_mul upperModulus_integral hp hk, ← normalizedAbs_eq_of_norm_eq ha,
    normalizedAbs_inv, inv_inv]
  change (NNReal.sqrt ((distribHaarChar F (upperEntry F b))^2) : ℝ) = normalizedAbs F (upperEntry F b)
  rw [NNReal.sqrt_sq,normalizedAbs_unit]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
