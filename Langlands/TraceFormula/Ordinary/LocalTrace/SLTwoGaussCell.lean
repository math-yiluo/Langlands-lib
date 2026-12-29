import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoWidthVolume

/-! # Gauss coordinates on a conull subset of SL₂ -/

noncomputable section

open scoped Classical
open Matrix MeasureTheory Filter

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "P" => diagonal F × F × F

/-- Upper triangular root group coordinate. -/
def upperShear (v : F) : G := ⟨!![1, v; 0, 1], by simp [det_fin_two]⟩

theorem upperShear_add (v w : F) : upperShear (v + w) = upperShear v * upperShear w := by
  ext i j
  change _ = ((upperShear v).val * (upperShear w).val) i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [upperShear, add_comm]

theorem continuous_upperShear : Continuous (upperShear (F := F)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- The diagonal element with prescribed first entry, extended at zero by the identity. -/
def torusParameter (a : F) : diagonal F := if h : a = 0 then 1 else diagUnit (Units.mk0 a h)

theorem torusParameter_fst {a : F} (ha : a ≠ 0) : (torusParameter a).val.val 0 0 = a := by
  rw [torusParameter, dite_eq_right ha]
  rfl

theorem torusParameter_entry (t : diagonal F) : torusParameter (t.val.val 0 0) = t := by
  have hn : t.val.val 0 0 ≠ 0 := (diagonalEquiv.symm t).ne_zero
  rw [torusParameter, dite_eq_right hn]
  rw [show Units.mk0 (t.val.val 0 0) hn = diagonalEquiv.symm t from Units.ext rfl]
  exact diagonalEquiv.apply_symm_apply t

/-- Gauss cell with the diagonal factor placed on the right. -/
def gaussCell (p : P) : G := lowerShear p.2.1 * upperShear p.2.2 * p.1.val

/-- Inverse coordinates on the open set where the first entry does not vanish. -/
def gaussCoords (g : G) : P :=
  (torusParameter (g.val 0 0), g.val 1 0 / g.val 0 0, g.val 0 1 * g.val 0 0)

theorem continuous_gaussCell : Continuous (gaussCell (F := F)) := by
  have := continuous_lowerShear (F := F)
  have := continuous_upperShear (F := F)
  unfold gaussCell
  fun_prop

theorem gaussCell_entries (t : diagonal F) (x y : F) :
    (gaussCell (t,x,y)).val = !![t.val.val 0 0, y * t.val.val 1 1;
      x * t.val.val 0 0, (x * y + 1) * t.val.val 1 1] := by
  change (lowerShear x).val * (upperShear y).val * t.val.val = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, lowerShear, upperShear,
      t.property.1, t.property.2]

theorem gaussCoords_gaussCell (p : P) : gaussCoords (gaussCell p) = p := by
  rcases p with ⟨t,x,y⟩
  have hn : t.val.val 0 0 ≠ 0 := (diagonalEquiv.symm t).ne_zero
  have hd : t.val.val 1 1 * t.val.val 0 0 = 1 := (diagonalEquiv.symm t).inv_val
  simp [gaussCoords, gaussCell_entries, torusParameter_entry, hn, mul_assoc, hd]

theorem gaussCell_gaussCoords {g : G} (hg : g.val 0 0 ≠ 0) : gaussCell (gaussCoords g) = g := by
  have hd := g.property
  rw [det_fin_two] at hd
  apply Subtype.ext
  rw [gaussCoords, gaussCell_entries, torusParameter, dite_eq_right hg]
  change !![g.val 0 0, g.val 0 1 * g.val 0 0 * (g.val 0 0)⁻¹;
    g.val 1 0 / g.val 0 0 * g.val 0 0,
    (g.val 1 0 / g.val 0 0 * (g.val 0 1 * g.val 0 0) + 1) * (g.val 0 0)⁻¹] = g.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hg]
  field_simp
  linear_combination -hd

theorem gaussCell_left (u : F) (p : P) :
    lowerShear u * gaussCell p = gaussCell (p.1,u + p.2.1,p.2.2) := by
  simp [gaussCell, lowerShear_add, mul_assoc]

theorem gaussCell_right (t : diagonal F) (p : P) :
    gaussCell p * t.val = gaussCell (p.1 * t,p.2) := by
  simp [gaussCell, mul_assoc]

theorem gaussCell_upper (v : F) (p : P) : gaussCell p * upperShear v =
    gaussCell (p.1,p.2.1,p.2.2 + p.1.val.val 0 0 ^ 2 * v) := by
  have he : p.1.val * upperShear v = upperShear (p.1.val.val 0 0 ^ 2 * v) * p.1.val := by
    have hd : p.1.val.val 0 0 * p.1.val.val 1 1 = 1 := (diagonalEquiv.symm p.1).val_inv
    apply Subtype.ext
    change p.1.val.val * (upperShear v).val = (upperShear (p.1.val.val 0 0 ^ 2 * v)).val * p.1.val.val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, upperShear, p.1.property.1, p.1.property.2]
    linear_combination -p.1.val.val 0 0 * v * hd
  simp [gaussCell, upperShear_add, mul_assoc, he]

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]

theorem measurable_torusParameter [MeasurableSpace F] [BorelSpace F] :
    Measurable (torusParameter (F := F)) := by
  apply measurable_of_continuousOn_compl_singleton (0 : F)
  apply diagonalEquiv.symm.toHomeomorph.isInducing.continuousOn_iff.mpr
  apply Units.isEmbedding_val₀.continuousOn_iff.mpr
  refine continuousOn_id.congr ?_
  intro a ha
  exact torusParameter_fst ha

theorem measurable_gaussCoords [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F] :
    Measurable (gaussCoords (F := F)) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have h (i j : Fin 2) : Measurable (fun g : G => g.val i j) := Continuous.measurable (by fun_prop)
  exact (measurable_torusParameter.comp (h 0 0)).prodMk
    (((h 1 0).div (h 0 0)).prodMk ((h 0 1).mul (h 0 0)))

theorem ae_gaussCell [LocallyCompactSpace F] (dg : Measure G) [dg.IsHaarMeasure] :
    ∀ᵐ g ∂dg, gaussCell (gaussCoords g) = g := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  let μ : Measure F := Measure.addHaar
  have hm : MeasurableSet {z : G × F | (upperShear z.2 * z.1).val 0 0 ≠ 0} := by
    have := continuous_upperShear (F := F)
    exact (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet
  have h : ∀ᵐ g ∂dg, ∀ᵐ u ∂μ, (upperShear u * g).val 0 0 ≠ 0 := by
    filter_upwards with g
    have hne : ∀ᵐ u ∂μ, u ≠ -(g.val 0 0) / g.val 1 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with u hu
    change ((upperShear u).val * g.val) 0 0 ≠ 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, upperShear]
    intro he
    by_cases hc : g.val 1 0 = 0
    · have hd := g.property
      simp [hc] at he
      rw [det_fin_two] at hd
      simp [hc, he] at hd
    · exact hu ((eq_div_iff hc).mpr (eq_neg_of_add_eq_zero_right he))
  obtain ⟨u, hu⟩ := ((Measure.ae_ae_comm hm).mp h).exists
  apply Eventually.mono _ (fun _ => gaussCell_gaussCoords)
  rw [← map_mul_left_eq_self dg (upperShear u)]
  exact (ae_map_iff (measurable_const.mul measurable_id').aemeasurable
    (isOpen_ne_fun (by fun_prop) continuous_const).measurableSet).mpr hu

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
