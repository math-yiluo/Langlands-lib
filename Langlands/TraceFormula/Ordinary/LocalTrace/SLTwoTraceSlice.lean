import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTraceCell
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTracePushforward

/-! # Integration on the trace slices of the split cell -/

noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]
  [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]

local notation "G" => SpecialLinearGroup (Fin 2) F

/-- The integral in the upper entries with fixed trace, using additive Haar
coordinates and the reciprocal scale of the upper right entry. -/
def traceSlice (f : G → ℝ≥0∞) (z : F) : ℝ≥0∞ :=
  ∫⁻ b, (haarScale b)⁻¹ * ∫⁻ a, f (traceCell (torusParameter b,a,z)) ∂μ ∂μ

variable {f : SpecialLinearGroup (Fin 2) F → ℝ≥0∞}

private theorem measurable_traceRow (hf : Measurable f) (z : F) :
    Measurable (fun b : F => ∫⁻ a, f (traceCell (torusParameter b,a,z)) ∂μ) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := secondCountable_group (F := F)
  apply Measurable.lintegral_prod_right
  exact hf.comp (continuous_traceCell.measurable.comp
    ((measurable_torusParameter.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const)))

variable [IsUltrametricDist F]

theorem measurable_traceSlice (hf : Measurable f) : Measurable (traceSlice μ f) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := secondCountable_group (F := F)
  unfold traceSlice
  apply Measurable.lintegral_prod_right
  refine (measurable_haarScale.comp measurable_snd).inv.mul ?_
  apply Measurable.lintegral_prod_right
  exact hf.comp (continuous_traceCell.measurable.comp
    ((measurable_torusParameter.comp (measurable_snd.comp measurable_fst)).prodMk
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))

omit [IsUltrametricDist F] in
private theorem lintegral_traceRow (hf : Measurable f) (γ : diagonal F) (y b : F)
    (hb : -eigenGap γ * y = b) (hn : b ≠ 0) :
    (∫⁻ x, f (splitConjugacy (γ,gaussQuotient (x,y))) ∂μ) =
      (haarScale b)⁻¹ * ∫⁻ a, f (traceCell (torusParameter b,a,
        γ.val.val 0 0 + γ.val.val 1 1)) ∂μ := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := secondCountable_group (F := F)
  let g (a : F) := f (traceCell (torusParameter b,a,γ.val.val 0 0 + γ.val.val 1 1))
  have hg : Measurable g := hf.comp (continuous_traceCell.measurable.comp
    (measurable_const.prodMk (measurable_id'.prodMk measurable_const)))
  have hg' : Measurable (fun a => g (γ.val.val 0 0 + a)) := hg.comp (measurable_const_add _)
  calc
    _ = ∫⁻ x, g (γ.val.val 0 0 + (-b)*x) ∂μ := by
      apply lintegral_congr
      intro x
      rw [gaussQuotient_eq_traceCell γ x y hb hn, neg_mul, ← sub_eq_add_neg]
    _ = _ := by
      rw [lintegral_mul_field μ (neg_ne_zero.mpr hn) hg', haarScale_neg,
        lintegral_add_left_eq_self]

/-- At a fixed eigenvalue, the two root coordinates consume one of the two
powers of the eigenvalue gap in the discriminant. -/
theorem lintegral_gauss_orbit (hf : Measurable f) (γ : diagonal F) :
    haarScale (discriminant F γ) *
        (∫⁻ p, f (splitConjugacy (γ,gaussQuotient p)) ∂μ.prod μ) =
      haarScale (eigenGap γ) * traceSlice μ f (γ.val.val 0 0 + γ.val.val 1 1) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := secondCountable_group (F := F)
  rw [discriminant_eq_neg_gap_sq, haarScale_neg, sq, haarScale_mul]
  by_cases hn : eigenGap γ = 0
  · simp [hn]
  let z := γ.val.val 0 0 + γ.val.val 1 1
  let g (b : F) := (haarScale b)⁻¹ * ∫⁻ a, f (traceCell (torusParameter b,a,z)) ∂μ
  have hg : Measurable g := measurable_haarScale.inv.mul (measurable_traceRow μ hf z)
  have hm : Measurable (fun p : F × F => f (splitConjugacy (γ,gaussQuotient p))) := by
    apply hf.comp
    simp_rw [splitConjugacy_gaussQuotient]
    apply Continuous.measurable
    have := continuous_lowerShear (F := F)
    have := continuous_upperShear (F := F)
    fun_prop
  have hi : (∫⁻ p, f (splitConjugacy (γ,gaussQuotient p)) ∂μ.prod μ) =
      (haarScale (eigenGap γ))⁻¹ * traceSlice μ f z := by
    rw [lintegral_prod_symm _ hm.aemeasurable]
    refine Eq.trans (b := ∫⁻ y, g (-eigenGap γ * y) ∂μ) ?_ ?_
    · apply lintegral_congr_ae
      have h0 : ∀ᵐ y ∂μ, y ≠ (0 : F) := by simp [ae_iff]
      filter_upwards [h0] with y hy
      exact lintegral_traceRow μ hf γ y _ rfl (mul_ne_zero (neg_ne_zero.mpr hn) hy)
    · rw [lintegral_mul_field μ (neg_ne_zero.mpr hn) hg, haarScale_neg]
      rfl
  rw [hi, mul_assoc, ← mul_assoc (haarScale (eigenGap γ)) _ (traceSlice μ f z),
    ENNReal.mul_inv_cancel (haarScale_ne_zero hn) (haarScale_ne_top _), one_mul]

variable (dt : Measure (diagonal F)) [dt.IsHaarMeasure]

/-- Integration over the torus converts the remaining gap to the trace
Jacobian. The same torus Haar measure appears in the upper right entry. -/
theorem lintegral_gauss_split (hf : Measurable f) :
    (∫⁻ γ : diagonal F, haarScale (discriminant F γ) *
        (∫⁻ p, f (splitConjugacy (γ,gaussQuotient p)) ∂μ.prod μ) ∂dt) =
      2 * ∫⁻ z in splitTraces F, ∫⁻ t, ∫⁻ a, f (traceCell (t,a,z)) ∂μ ∂dt ∂μ := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := secondCountable_group (F := F)
  obtain ⟨k,hk⟩ := exists_lintegral_diagonal μ dt
  have hm := measurable_traceSlice μ hf
  have H (z : F) : (∫⁻ t, ∫⁻ a, f (traceCell (t,a,z)) ∂μ ∂dt) =
      k * traceSlice μ f z := by
    refine hk (fun t => ∫⁻ a, f (traceCell (t,a,z)) ∂μ) ?_
    apply Measurable.lintegral_prod_right
    exact hf.comp (continuous_traceCell.measurable.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  let g (t : diagonal F) := haarScale (eigenGap t) * traceSlice μ f (t.val.val 0 0 + t.val.val 1 1)
  have hg : Measurable g :=
    (measurable_haarScale.comp (show Continuous (eigenGap (F := F)) by unfold eigenGap; fun_prop).measurable).mul
      (hm.comp (show Continuous (fun t : diagonal F => t.val.val 0 0 + t.val.val 1 1) by fun_prop).measurable)
  simp_rw [lintegral_gauss_orbit μ hf, H]
  rw [lintegral_const_mul _ hm, hk g hg, mul_left_comm (2 : ℝ≥0∞), ← lintegral_fieldTrace μ hm]
  congr 1
  apply lintegral_congr_ae
  have h0 : ∀ᵐ x ∂μ, x ≠ (0 : F) := by simp [ae_iff]
  filter_upwards [h0] with x hx
  unfold g eigenGap fieldTrace
  rw [torusParameter, dite_eq_right hx]
  rfl

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
