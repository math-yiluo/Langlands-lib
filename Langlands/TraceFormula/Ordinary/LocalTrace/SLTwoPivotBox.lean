import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTraceCell
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoFieldDensity

/-! # Haar volume of boxes around a nonzero pivot in SL₂ -/

noncomputable section

open Matrix MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "P" => diagonal F × F × F

/-- Upper left pivot in a torus set and the two off-diagonal entries
in independently scaled integral balls. -/
def pivotBox (S : Set (diagonal F)) (b c : F) : Set G :=
  {x | x.val 0 0 ≠ 0 ∧ torusParameter (x.val 0 0) ∈ S ∧
    ‖x.val 0 1‖ ≤ ‖b‖ ∧ ‖x.val 1 0‖ ≤ ‖c‖}

variable [LocallyCompactSpace F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
  [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure]

omit [LocallyCompactSpace F] in
private theorem measurableSet_pivotBox {S : Set (diagonal F)} (hs : MeasurableSet S) (b c : F) :
    MeasurableSet (pivotBox S b c) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have ha : Measurable (fun x : G => x.val 0 0) := Continuous.measurable (by fun_prop)
  exact (ha (measurableSet_singleton (0 : F))).compl.inter
    (((measurable_torusParameter.comp ha) hs).inter ((isClosed_le
      (show Continuous (fun x : G => ‖x.val 0 1‖) by fun_prop) continuous_const).measurableSet.inter
      (isClosed_le (show Continuous (fun x : G => ‖x.val 1 0‖) by fun_prop) continuous_const).measurableSet))

omit [MeasurableSpace G] [BorelSpace G] in
private theorem measure_scaled_ball [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] (a : F) :
    μ (closedBall 0 ‖a‖) = haarScale a * μ (closedBall 0 1) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  by_cases h : a = 0
  · simp [h]
  rw [← smul_unitClosedBall]
  change μ ((Units.mk0 a h) • closedBall (0 : F) 1) = _
  rw [← distribHaarChar_mul, haarScale, normalizedAbs, dite_eq_right h, ENNReal.ofReal_coe_nnreal]

private theorem measure_pivotBox_gauss [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] {r : ℝ≥0} (hr : gaussMeasure dg = r • dt.prod (μ.prod μ))
    {S : Set (diagonal F)} (hs : MeasurableSet S) (b c : F) :
    dg (pivotBox S b c) = dt S * haarScale b * haarScale c *
      (r * μ (closedBall 0 1) * μ (closedBall 0 1)) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := secondCountable_group (F := F)
  have := sigmaFinite_diagonal dt
  have hB := measurableSet_pivotBox hs b c
  rw [← map_gaussCell dg, hr, Measure.map_apply continuous_gaussCell.measurable hB,
    Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
    Measure.prod_apply (continuous_gaussCell.measurable hB)]
  let A := haarScale b * haarScale c * (μ (closedBall 0 1) * μ (closedBall 0 1))
  have he (t : diagonal F) : μ.prod μ ((fun p => (t,p)) ⁻¹' (gaussCell ⁻¹' pivotBox S b c)) =
      S.indicator (fun _ => A) t := by
    let u := t.val.val 0 0
    let v := t.val.val 1 1
    have hu : u ≠ 0 := (diagonalEquiv.symm t).ne_zero
    have huv : u * v = 1 := (diagonalEquiv.symm t).val_inv
    have hvu : v * u = 1 := (diagonalEquiv.symm t).inv_val
    have hp (x y : F) : (t,x,y) ∈ gaussCell ⁻¹' pivotBox S b c ↔
        t ∈ S ∧ ‖y*v‖ ≤ ‖b‖ ∧ ‖x*u‖ ≤ ‖c‖ := by
      simp [pivotBox, gaussCell_entries, torusParameter_entry, show t.val.val 0 0 ≠ 0 from hu, u, v]
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht]
      have hmul (x a d e : F) (h : d*e = 1) : ‖x*d‖ ≤ ‖a‖ ↔ x ∈ closedBall 0 ‖a*e‖ := by
        have he : 0 < ‖e‖ := norm_pos_iff.mpr (right_ne_zero_of_mul_eq_one h)
        rw [mem_closedBall, dist_zero_right, ← mul_le_mul_iff_left₀ he, ← norm_mul, mul_assoc, h, mul_one,
          norm_mul]
      have eq : (fun p => (t,p)) ⁻¹' (gaussCell ⁻¹' pivotBox S b c) =
          closedBall 0 ‖c*v‖ ×ˢ closedBall 0 ‖b*u‖ := by
        ext ⟨x,y⟩
        rw [mem_preimage, hp, mem_prod, hmul y b v u hvu, hmul x c u v huv]
        simp [ht, and_comm]
      rw [eq, Measure.prod_prod, measure_scaled_ball, measure_scaled_ball, haarScale_mul, haarScale_mul]
      have h₁ : haarScale u * haarScale v = 1 := by
        rw [← haarScale_mul, huv, show (1 : F) = (↑(1 : Fˣ) : F) from rfl, haarScale_unit]
        simp
      unfold A
      conv_rhs => rw [← one_mul (haarScale b), ← h₁]
      ac_rfl
    · rw [Set.indicator_of_notMem ht, show (fun p => (t,p)) ⁻¹' (gaussCell ⁻¹' pivotBox S b c) = ∅ by
        exact Set.eq_empty_of_forall_notMem fun ⟨x,y⟩ h => ht ((hp x y).mp h).1, measure_empty]
  simp_rw [he]
  rw [lintegral_indicator hs, setLIntegral_const]
  unfold A
  ac_rfl

variable [IsUltrametricDist F]

omit [LocallyCompactSpace F] [MeasurableSpace G] [BorelSpace G] in
private theorem unit_pivotBox_subset :
    pivotBox {t : diagonal F | ‖t.val.val 0 0‖ = 1} 1 1 ⊆ (integral F : Set G) := by
  rintro x ⟨ha, hu, hb, hc⟩
  change ‖(torusParameter (x.val 0 0)).val.val 0 0‖ = 1 at hu
  rw [torusParameter_fst ha] at hu
  rw [norm_one] at hb hc
  have hd := x.property
  rw [det_fin_two, sub_eq_iff_eq_add] at hd
  have hd' : ‖x.val 1 1‖ ≤ 1 := by
    conv_lhs => rw [← one_mul ‖x.val 1 1‖, ← hu, ← norm_mul, hd]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_one, norm_mul]
    exact max_le le_rfl ((mul_le_mul hb hc (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  intro i j
  fin_cases i <;> fin_cases j
  · exact hu.le
  · exact hb
  · exact hc
  · exact hd'

/-- With torus units of mass one, the group volume of a pivot box is bounded
by the torus mass times the two field scales times the integral subgroup volume. -/
theorem measure_pivotBox_le (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
    {S : Set (diagonal F)} (hs : MeasurableSet S) (b c : F) :
    dg (pivotBox S b c) ≤ dt S * haarScale b * haarScale c * dg (integral F) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let μ : Measure F := Measure.addHaar
  have : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  obtain ⟨r,hr⟩ := gaussMeasure_eq dg dt μ
  have hu : MeasurableSet {t : diagonal F | ‖t.val.val 0 0‖ = 1} :=
    (isClosed_eq (show Continuous (fun t : diagonal F => ‖t.val.val 0 0‖) by fun_prop)
      continuous_const).measurableSet
  have h₁ : haarScale (1 : F) = 1 := by
    simpa using haarScale_unit (1 : Fˣ)
  have he := measure_pivotBox_gauss dg dt μ hr hu 1 1
  rw [ht, h₁, one_mul, one_mul, one_mul] at he
  rw [measure_pivotBox_gauss dg dt μ hr hs b c, ← he]
  exact mul_le_mul_right (measure_mono unit_pivotBox_subset) _

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
