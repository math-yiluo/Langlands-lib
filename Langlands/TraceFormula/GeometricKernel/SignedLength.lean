import Langlands.TraceFormula.GeometricKernel.OppositePair
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

open MeasureTheory
open scoped Classical

namespace Langlands.TraceFormula.GeometricKernel.Adelic.AffineCuts

/-- Closed interval in the forward direction, negative open interval
in the reverse direction. The endpoint convention records strict cutoffs. -/
def intervalWeight (x y t : ℝ) : ℂ :=
  (Set.Icc x y).indicator (fun _ => (1 : ℂ)) t -
  (Set.Ioo y x).indicator (fun _ => (1 : ℂ)) t

theorem integral_intervalWeight (x y : ℝ) :
    (∫ t, intervalWeight x y t) = ((y - x : ℝ) : ℂ) := by
  have hc : Integrable ((Set.Icc x y).indicator (fun _ => (1 : ℂ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have ho : Integrable ((Set.Ioo y x).indicator (fun _ => (1 : ℂ))) :=
    (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const measure_Ioo_lt_top.ne)
  unfold intervalWeight
  rw [integral_sub hc ho, integral_indicator_const _ measurableSet_Icc,
    integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo,
    Complex.real_smul,Complex.real_smul,mul_one,mul_one,← Complex.ofReal_sub,
    ← neg_sub y x,max_zero_sub_max_neg_zero_eq_self]

variable {idx E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  (a : AffineCuts idx E) (P : OppositePair a.linear)

/-- Lower endpoint in the coordinate of the right wall. -/
def lowerEnd : ℝ := a.level P.left / a.linear P.left P.axis

theorem mem_positive_iff {K : Set E} (hK : IsCompact K)
    (hs : Function.support a.facetWeight ⊆ K) (v : E) (k : idx) :
    k ∈ a.positive v ↔ (k = P.right ∧ a.level P.right < a.linear P.right v) ∨
      (k = P.left ∧ a.linear P.right v < a.lowerEnd P) := by
  have h := P.distinct
  change a.level k < a.linear k v ↔ _
  by_cases hr : k = P.right
  · subst k
    simp [h]
  by_cases hl : k = P.left
  · subst k
    simp only [hr,false_and,false_or,true_and,lowerEnd,lt_div_iff_of_neg P.left_neg]
    rw [← P.linear_eq P.left v]
  have hz := P.vanishes k hr hl
  have hp : 0 < a.linear P.right P.axis := by rw [P.right_one]; exact one_pos
  have hn := a.level_nonneg_of_linear_zero hK hs hp hz
  simp [hr,hl,hz,not_lt.mpr hn]

theorem facetWeight_eq_intervalWeight {K : Set E} (hK : IsCompact K)
    (hs : Function.support a.facetWeight ⊆ K) (v : E) :
    a.facetWeight v = intervalWeight (a.lowerEnd P) (a.level P.right) (a.linear P.right v) := by
  let t := a.linear P.right v
  let x := a.lowerEnd P
  let y := a.level P.right
  have hm (k : idx) : k ∈ a.positive v ↔ (k = P.right ∧ y < t) ∨ (k = P.left ∧ t < x) :=
    a.mem_positive_iff P hK hs v k
  change a.facetWeight v = intervalWeight x y t
  by_cases hr : y < t <;> by_cases hl : t < x
  · have he : a.positive v = {P.right,P.left} := by ext k; simp [hm,hr,hl]
    simp [facetWeight,he,Set.ncard_pair P.distinct,intervalWeight,Set.indicator,hr,hl,
      not_le.mpr hr]
    norm_num
  · have he : a.positive v = {P.right} := by ext k; simp [hm,hr,hl]
    simp [facetWeight,he,intervalWeight,Set.indicator,hl,not_le.mpr hr]
  · have he : a.positive v = {P.left} := by ext k; simp [hm,hr,hl]
    simp [facetWeight,he,intervalWeight,Set.indicator,hr,not_le.mpr hl]
  · have he : a.positive v = ∅ := by ext k; simp [hm,hr,hl]
    simp [facetWeight,he,intervalWeight,Set.indicator,hr,le_of_not_gt hr,le_of_not_gt hl]

variable [ContinuousSMul ℝ E] [IsTopologicalAddGroup E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Density of the given Haar measure in the coordinate of an opposite pair. -/
def OppositePair.scale {l : idx → E →L[ℝ] ℝ} (Q : OppositePair l) : ℝ :=
  Measure.addHaarScalarFactor (μ.map Q.coord) volume

theorem OppositePair.scale_pos {l : idx → E →L[ℝ] ℝ} (Q : OppositePair l) : 0 < Q.scale μ :=
  Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map Q.coord) volume

/-- The integral is the signed length with respect to the given Haar measure,
including the case in which the two endpoints cross. -/
theorem integral_eq_signedLength {K : Set E} (hK : IsCompact K)
    (hs : Function.support a.facetWeight ⊆ K) :
    (∫ v, a.facetWeight v ∂μ) = ((P.scale μ * (a.level P.right - a.lowerEnd P) : ℝ) : ℂ) := by
  let f := intervalWeight (a.lowerEnd P) (a.level P.right)
  have he : a.facetWeight = fun v => f (P.coord v) :=
    funext (a.facetWeight_eq_intervalWeight P hK hs)
  have hm : MeasurableEmbedding P.coord :=
    P.coord.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [he,← hm.integral_map f, Measure.isAddLeftInvariant_eq_smul (μ.map P.coord) volume,
    integral_smul_nnreal_measure]
  unfold f
  rw [integral_intervalWeight,NNReal.smul_def,Complex.real_smul,
    Complex.ofReal_mul]
  rfl

end Langlands.TraceFormula.GeometricKernel.Adelic.AffineCuts
