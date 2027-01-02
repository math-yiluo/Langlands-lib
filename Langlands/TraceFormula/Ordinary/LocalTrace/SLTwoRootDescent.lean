import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoLowerCoordinates
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoOrbitalDecay

/-! # Descent of split orbital integrals to the lower root group of SL₂ -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory Langlands.HarmonicAnalysis
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)
local notation "K" => (integral F : Set G)

/-- Slope in the lower root coordinate when the torus factor is placed first. -/
def rootSlope (t : diagonal F) : F := t.val.val 0 0 * eigenGap t

theorem rootSlope_ne_zero {t : diagonal F} (ht : eigenGap t ≠ 0) : rootSlope t ≠ 0 :=
  mul_ne_zero (diagonalEquiv.symm t).ne_zero ht

theorem lowerShear_conjugate (t : diagonal F) (u : F) :
    lowerShear u * t.val * (lowerShear u)⁻¹ = t.val * lowerShear (rootSlope t * u) := by
  have h : t.val.val 1 1 * t.val.val 0 0 = 1 := (diagonalEquiv.symm t).inv_val
  rw [← lowerShear_neg]
  apply Subtype.ext
  change (lowerShear u).val * t.val.val * (lowerShear (-u)).val =
    t.val.val * (lowerShear (rootSlope t * u)).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, lowerShear,
      t.property.1, t.property.2]
  rw [rootSlope, ← mul_assoc, ← mul_assoc, h, one_mul, eigenGap]
  ring

/-- Quotient point for the root variable `v` in `t n(v)`. -/
def rootQuotient (t : diagonal F) (p : G × F) : Q :=
  lowerQuotient (p.1, (rootSlope t)⁻¹ * p.2)

theorem splitConjugacy_rootQuotient {t : diagonal F} (hg : eigenGap t ≠ 0) (p : G × F) :
    splitConjugacy (t, rootQuotient t p) = p.1 * (t.val * lowerShear p.2) * p.1⁻¹ := by
  let u := (rootSlope t)⁻¹ * p.2
  let x := p.1 * lowerShear u
  obtain ⟨r, hr⟩ := QuotientGroup.mk_out_eq_mul (diagonal F) x
  have hc : r.val * t.val = t.val * r.val := congrArg Subtype.val (diagonal_mul_comm r t)
  change (QuotientGroup.mk x : Q).out * t.val * (QuotientGroup.mk x : Q).out⁻¹ = _
  rw [hr, mul_assoc x r.val t.val, hc]
  have hv : rootSlope t * u = p.2 := mul_inv_cancel_left₀ (rootSlope_ne_zero hg) _
  have he := lowerShear_conjugate t u
  rw [hv] at he
  rw [← he]
  unfold x
  group

variable [IsUltrametricDist F] [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))
  (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) (hw : IsWeilQuotient F dg dt dq)

local notation "dkn" => Measure.prod (Measure.restrict dg K) (rootMeasure (F := F))

include ht hw in
theorem measurePreserving_rootQuotient {t : diagonal F} (hg : eigenGap t ≠ 0) :
    MeasurePreserving (rootQuotient t) dkn (haarScale (rootSlope t) • dq) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let a := Units.mk0 (rootSlope t) (rootSlope_ne_zero hg)
  let L := fun v : F => (↑a⁻¹ : F) * v
  have hL : Measurable L := (continuous_const_mul _).measurable
  have he : rootMeasure.map L = haarScale (rootSlope t) • rootMeasure := by
    change rootMeasure.map (fun v : F => (↑a⁻¹ : F) * v) = haarScale (a : F) • rootMeasure
    rw [map_mul_left_eq_inv_distribHaarChar, map_inv, inv_inv, haarScale_unit]
    rfl
  have h := measurePreserving_lowerQuotient dg dt dq ht hw
  have hm : Measurable (Prod.map (id : G → G) L) := measurable_id.prodMap hL
  change MeasurePreserving (lowerQuotient ∘ Prod.map id L) dkn _
  refine ⟨h.measurable.comp hm, ?_⟩
  rw [← Measure.map_map h.measurable hm, ← Measure.map_prod_map _ _ measurable_id hL,
    Measure.map_id, he, Measure.prod_smul_right, Measure.map_smul _ h.measurable.aemeasurable,
    h.map_eq]

/-- Root integrand with a function of the unscaled width. -/
def rootIntegrand (b : ℝ → ℝ) (f : G → ℂ) (t : diagonal F) (p : G × F) : ℂ :=
  f (p.1 * (t.val * lowerShear p.2) * p.1⁻¹) *
    (b (Real.log (max ‖(rootSlope t)⁻¹ * p.2‖ 1)) : ℂ)

/-- Compact average of the normalized lower constant term with width multiplier. -/
def rootDescent (b : ℝ → ℝ) (f : G → ℂ) (t : diagonal F) : ℂ :=
  (normalizedAbs F (t.val.val 1 1) : ℂ) * ∫ p, rootIntegrand b f t p ∂dkn

include ht hw in
/-- On regular diagonal elements the square root of the discriminant cancels
against the root Jacobian up to the square root of the lower modulus. -/
theorem singleOrbital_eq_rootDescent {b : ℝ → ℝ} {f : G → ℂ} {t : diagonal F}
    (hg : eigenGap t ≠ 0)
    (hi : Integrable (fun q => f (splitConjugacy (t,q)) * (b (quotientWidth q) : ℂ)) dq) :
    Integrable (rootIntegrand b f t) dkn ∧
      singleOrbital dq (b ∘ quotientWidth) f t = rootDescent dg b f t := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let φ := fun q => f (splitConjugacy (t,q)) * (b (quotientWidth q) : ℂ)
  have hp := measurePreserving_rootQuotient dg dt dq ht hw hg
  have hφ : Integrable φ (Measure.map (rootQuotient t) dkn) := by
    rw [hp.map_eq]
    exact hi.smul_measure (haarScale_ne_top _)
  have he : φ ∘ rootQuotient t =ᵐ[dkn] rootIntegrand b f t := by
    have hk : ∀ᵐ p ∂dkn, p.1 ∈ K := Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem isCompact_integral.measurableSet)
    filter_upwards [hk] with p h
    simp only [φ, Function.comp_apply, splitConjugacy_rootQuotient hg, rootIntegrand]
    rw [rootQuotient, quotientWidth_lowerQuotient h]
  refine ⟨(hφ.comp_measurable hp.measurable).congr he, ?_⟩
  have hdet : t.val.val 1 1 * t.val.val 0 0 = 1 := (diagonalEquiv.symm t).inv_val
  have hscale : normalizedAbs F (t.val.val 1 1) * (haarScale (rootSlope t)).toReal =
      normalizedAbs F (eigenGap t) := by
    rw [haarScale, ENNReal.toReal_ofReal (normalizedAbs_nonneg _), ← normalizedAbs_mul,
      rootSlope, ← mul_assoc, hdet, one_mul]
  change (Real.sqrt (normalizedAbs F (discriminant F t)) : ℂ) * (∫ q, φ q ∂dq) = _
  rw [rootDescent, ← integral_congr_ae he]
  simp only [Function.comp_apply]
  rw [← integral_map hp.measurable.aemeasurable
    hφ.aestronglyMeasurable, hp.map_eq, integral_smul_measure, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, hscale, Uniformizer.sqrt_discriminant]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
