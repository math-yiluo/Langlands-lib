import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGaussHaar
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoRegularSupport

/-! # Gauss coordinates for split conjugacy on SL₂ -/

noncomputable section

open Matrix MeasureTheory
open scoped NNReal ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)

/-- The two root parameters of the diagonal quotient on the Gauss cell. -/
def gaussQuotient (p : F × F) : Q := QuotientGroup.mk (lowerShear p.1 * upperShear p.2)

theorem mk_gaussCell (t : diagonal F) (p : F × F) :
    (QuotientGroup.mk (gaussCell (t,p)) : Q) = gaussQuotient p := by
  symm
  apply QuotientGroup.eq.mpr
  change _⁻¹ * (_ * t.val) ∈ diagonal F
  rw [inv_mul_cancel_left]
  exact t.property

theorem splitConjugacy_gaussQuotient (γ : diagonal F) (p : F × F) :
    splitConjugacy (γ, gaussQuotient p) =
    (lowerShear p.1 * upperShear p.2) * γ.val * (lowerShear p.1 * upperShear p.2)⁻¹ := by
  obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul (diagonal F) (lowerShear p.1 * upperShear p.2)
  have hc : t.val * γ.val = γ.val * t.val := congrArg Subtype.val (diagonal_mul_comm t γ)
  rw [splitConjugacy, gaussQuotient, ht, mul_assoc _ t.val γ.val, hc]
  group

/-- The upper right entry is linear in the second root parameter, with slope
minus the difference of the eigenvalues. -/
theorem gaussQuotient_entries (γ : diagonal F) (x y : F) :
    let g := splitConjugacy (γ,gaussQuotient (x,y))
    g.val 0 1 = -eigenGap γ * y ∧ g.val 0 0 = γ.val.val 0 0 - g.val 0 1 * x ∧
      Matrix.trace g.val = γ.val.val 0 0 + γ.val.val 1 1 := by
  rw [splitConjugacy_gaussQuotient]
  let m := (lowerShear x).val * (upperShear y).val
  change (m * γ.val.val * adjugate m) 0 1 = _ ∧
    (m * γ.val.val * adjugate m) 0 0 = γ.val.val 0 0 - (m * γ.val.val * adjugate m) 0 1 * x ∧
    Matrix.trace (m * γ.val.val * adjugate m) = _
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, m, adjugate_fin_two,
    γ.property.1, γ.property.2]
  simp [lowerShear, upperShear, eigenGap]
  constructor
  · ring
  · constructor <;> ring

variable [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))
  (μ : Measure F) [μ.IsAddHaarMeasure]

theorem measurable_gaussQuotient : Measurable (gaussQuotient (F := F)) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  apply QuotientGroup.measurable_coe.comp
  exact ((continuous_lowerShear.comp continuous_fst).mul
    (continuous_upperShear.comp continuous_snd)).measurable

theorem gaussQuotient_measure [IsUltrametricDist F]
    (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) (hw : IsWeilQuotient F dg dt dq)
    {c : ℝ≥0} (hc : gaussMeasure dg = c • dt.prod (μ.prod μ)) :
    dq = c • (μ.prod μ).map gaussQuotient := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := secondCountable_group (F := F)
  have := sigmaFinite_diagonal dt
  have := invInvariant_diagonal dt
  rw [eq_sliceMeasure dg dt dq ht hw]
  ext S hS
  have hm := (QuotientGroup.measurable_coe (S := diagonal F) hS).inter measurableSet_heightSlice
  rw [sliceMeasure, Measure.map_apply QuotientGroup.measurable_coe hS,
    Measure.restrict_apply (QuotientGroup.measurable_coe hS), ← map_gaussCell dg,
    Measure.map_apply continuous_gaussCell.measurable hm, hc,
    Measure.smul_apply, Measure.smul_apply, Measure.map_apply measurable_gaussQuotient hS,
    Measure.prod_apply_symm (continuous_gaussCell.measurable hm)]
  congr 1
  rw [← lintegral_indicator_one (measurable_gaussQuotient hS)]
  apply lintegral_congr
  intro p
  simp only [Set.preimage_inter, Set.preimage_preimage]
  by_cases h : gaussQuotient p ∈ S
  · rw [Set.indicator_of_mem (show p ∈ gaussQuotient ⁻¹' S from h)]
    simp only [Set.preimage, mk_gaussCell, h, true_and,
      Pi.one_apply, Set.inter_def, Set.mem_ofPred_eq]
    rw [← Measure.measure_inv]
    exact measure_heightSlice_fiber dt ht (lowerShear p.1 * upperShear p.2)
  · rw [Set.indicator_of_notMem (show p ∉ gaussQuotient ⁻¹' S from h)]
    simp [Set.preimage, Set.inter_def, mk_gaussCell, h]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
