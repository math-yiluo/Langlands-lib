import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Quotient integration from a measurable set of unit fiber mass -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace

variable {G : Type*} [Group G] [MeasurableSpace G] {M : Subgroup G}
  (μ : Measure G) (ν : Measure M) {B : Set G}

/-- Push forward the part of the group measure in a slice to the coset space. -/
def sliceMeasure (M : Subgroup G) (B : Set G) : Measure (G ⧸ M) :=
  (μ.restrict B).map QuotientGroup.mk

variable [MeasurableMul₂ G] [MeasurableInv G] [μ.IsMulRightInvariant] [SigmaFinite μ]
  [SigmaFinite ν] (hB : MeasurableSet B) (hν : ∀ y : G, ν {t : M | y * t.val⁻¹ ∈ B} = 1)

include hB hν in
/-- The redundant torus coordinate inside the slice has total mass one. -/
theorem map_mul_slice :
    ((μ.restrict B).prod ν).map (fun z : G × M => z.1 * z.2.val) = μ := by
  ext s hs
  have hm : Measurable (fun z : G × M => z.1 * z.2.val) := by fun_prop
  let S := {z : G × M | z.1 ∈ s ∧ z.1 * z.2.val⁻¹ ∈ B}
  have hS : MeasurableSet S := (measurable_fst hs).inter
    ((show Measurable (fun z : G × M => z.1 * z.2.val⁻¹) by fun_prop) hB)
  rw [Measure.map_apply hm hs]
  calc
    _ = μ.prod ν S := by
      rw [Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hS]
      apply lintegral_congr
      intro t
      rw [Measure.restrict_apply (measurable_prodMk_right (hm hs)),
        ← measure_preimage_mul_right μ t.val ((fun x => (x,t)) ⁻¹' S)]
      congr 1
      ext x
      simp [S]
    _ = ∫⁻ y, s.indicator (fun _ => (1 : ℝ≥0∞)) y ∂μ := by
      rw [Measure.prod_apply hS]
      apply lintegral_congr
      intro y
      by_cases hy : y ∈ s
      · simpa [S, hy, Set.indicator_of_mem] using hν y
      · simp [S, hy]
    _ = μ s := by simp [lintegral_indicator hs]

variable [ν.IsMulLeftInvariant] [MeasurableMul M]

omit [MeasurableMul₂ G] [MeasurableInv G] [μ.IsMulRightInvariant] [SigmaFinite μ] [SigmaFinite ν] in
private theorem integral_out_mul (φ : G → ℂ) (x : G) :
    (∫ t : M, φ ((QuotientGroup.mk x : G ⧸ M).out * t.val) ∂ν) =
      ∫ t : M, φ (x * t.val) ∂ν := by
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul M x
  rw [ha]
  simpa only [Subgroup.coe_mul, mul_assoc] using
    integral_mul_left_eq_self (μ := ν) (fun t : M => φ (x * t.val)) a

include hB hν in
private theorem ae_ae_slice {s : Set G} (hs : MeasurableSet s) (h0 : μ s = 0) :
    ∀ᵐ q ∂sliceMeasure μ M B, ∀ᵐ t : M ∂ν, q.out * t.val ∉ s := by
  let mass (x : G) := ν {t : M | x * t.val ∈ s}
  have hm : Measurable (fun z : G × M => z.1 * z.2.val) := by fun_prop
  have hm' : Measurable mass := measurable_measure_prodMk_left (hm hs)
  have he : (fun q : G ⧸ M => mass q.out) ∘ QuotientGroup.mk = mass := by
    funext x
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul M x
    simp only [Function.comp_apply, ha, mass]
    simpa only [Set.preimage_ofPred_eq, Subgroup.coe_mul, mul_assoc] using
      measure_preimage_mul ν a {t : M | x * t.val ∈ s}
  have hq : Measurable (fun q : G ⧸ M => mass q.out) := by
    rw [QuotientGroup.measurable_from_quotient, he]
    exact hm'
  have hp : ∀ᵐ z ∂(μ.restrict B).prod ν, z.1 * z.2.val ∉ s := by
    rw [← map_mul_slice μ ν hB hν] at h0
    exact ae_of_ae_map (μ := (μ.restrict B).prod ν) (p := fun y => y ∉ s)
      hm.aemeasurable (ae_iff.mpr (by simpa using h0))
  have hz : ∀ᵐ q ∂sliceMeasure μ M B, mass q.out = 0 := by
    rw [sliceMeasure, ae_map_iff QuotientGroup.measurable_coe.aemeasurable
      (measurableSet_eq_fun hq measurable_const)]
    change ∀ᵐ x ∂μ.restrict B, ((fun q : G ⧸ M => mass q.out) ∘ QuotientGroup.mk) x = 0
    rw [he]
    filter_upwards [ae_ae_of_ae_prod hp] with x hx
    simpa [ae_iff, mass] using hx
  filter_upwards [hz] with q hq'
  simpa [ae_iff, mass] using hq'

include hB hν in
/-- Weil integration with arbitrary coset representatives and integrable complex functions. -/
theorem integral_sliceMeasure {φ : G → ℂ} (hi : Integrable φ μ) :
    (∫ y, φ y ∂μ) = ∫ q, ∫ t : M, φ (q.out * t.val) ∂ν ∂sliceMeasure μ M B := by
  let m := fun z : G × M => z.1 * z.2.val
  have hm : Measurable m := by unfold m; fun_prop
  have hmap : ((μ.restrict B).prod ν).map m = μ := map_mul_slice μ ν hB hν
  let ψ := hi.aestronglyMeasurable.mk φ
  have hψ : Measurable ψ := hi.aestronglyMeasurable.measurable_mk
  have he : φ =ᵐ[μ] ψ := hi.aestronglyMeasurable.ae_eq_mk
  have hi' : Integrable ψ (((μ.restrict B).prod ν).map m) := hmap.symm ▸ hi.congr he
  obtain ⟨s, hs, hms, h0⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  have hq : Measurable (fun q : G ⧸ M => ∫ t : M, ψ (q.out * t.val) ∂ν) := by
    rw [QuotientGroup.measurable_from_quotient]
    simp only [Function.comp_def, integral_out_mul]
    exact ((hψ.comp hm).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  calc
    _ = ∫ y, ψ y ∂μ := integral_congr_ae he
    _ = ∫ z, ψ (m z) ∂(μ.restrict B).prod ν := by
      conv_lhs => rw [← hmap]
      exact integral_map hm.aemeasurable hi'.aestronglyMeasurable
    _ = ∫ q, ∫ t : M, ψ (q.out * t.val) ∂ν ∂sliceMeasure μ M B := by
      refine (integral_prod _ ((integrable_map_measure hi'.aestronglyMeasurable hm.aemeasurable).mp hi')).trans ?_
      rw [sliceMeasure, integral_map QuotientGroup.measurable_coe.aemeasurable hq.aestronglyMeasurable]
      simp only [Function.comp_apply, integral_out_mul, m]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_ae_slice μ ν hB hν hms h0] with q hq'
      apply integral_congr_ae
      filter_upwards [hq'] with t ht
      exact (not_not.mp (mt (@hs (q.out * t.val)) ht)).symm

end Langlands.TraceFormula.Ordinary.LocalTrace
