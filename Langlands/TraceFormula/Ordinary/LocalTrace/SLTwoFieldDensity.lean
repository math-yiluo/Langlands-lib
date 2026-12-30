import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGaussCell
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSplitBound
import Langlands.HarmonicAnalysis.UnitConjugation.UnitHaarDensity
import Langlands.HarmonicAnalysis.RectangularFourierCovarianceProof

/-! # Additive coordinates for Haar measure on the diagonal torus of SL₂ -/

noncomputable section

open Matrix MeasureTheory Set Langlands.HarmonicAnalysis
open scoped NNReal ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]

/-- The normalized field absolute value with values in the nonnegative extended reals. -/
def haarScale (x : F) : ℝ≥0∞ := ENNReal.ofReal (normalizedAbs F x)

theorem haarScale_unit (a : Fˣ) : haarScale (a : F) = distribHaarChar F a := by
  rw [haarScale, normalizedAbs, dite_eq_right a.ne_zero,
    show Units.mk0 (a : F) a.ne_zero = a from Units.ext rfl, ENNReal.ofReal_coe_nnreal]

theorem haarScale_ne_zero {x : F} (hx : x ≠ 0) : haarScale x ≠ 0 := by
  rw [show x = (Units.mk0 x hx).val from rfl, haarScale_unit]
  exact ENNReal.coe_ne_zero.mpr distribHaarChar_pos.ne'

theorem haarScale_ne_top (x : F) : haarScale x ≠ ∞ := ENNReal.ofReal_ne_top

@[simp] theorem haarScale_zero : haarScale (0 : F) = 0 := by simp [haarScale, normalizedAbs]

theorem haarScale_neg (x : F) : haarScale (-x) = haarScale x := by
  rw [haarScale, normalizedAbs_eq_of_norm_eq (norm_neg x), haarScale]

theorem haarScale_mul (x y : F) : haarScale (x*y) = haarScale x * haarScale y := by
  simp only [haarScale, normalizedAbs_mul, ENNReal.ofReal_mul (normalizedAbs_nonneg _)]

theorem haarScale_inv {x : F} (hx : x ≠ 0) : haarScale x⁻¹ = (haarScale x)⁻¹ := by
  let a := Units.mk0 x hx
  change haarScale (↑a⁻¹ : F) = (haarScale (a : F))⁻¹
  rw [haarScale_unit, haarScale_unit, map_inv,
    ENNReal.coe_inv (distribHaarChar_pos (A := F) (g := a)).ne']

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

theorem lintegral_mul_field {x : F} (hx : x ≠ 0) {f : F → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f (x*y) ∂μ) = (haarScale x)⁻¹ * ∫⁻ y, f y ∂μ := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let a := Units.mk0 x hx
  change (∫⁻ y, f ((a : F)*y) ∂μ) = (haarScale (a : F))⁻¹ * ∫⁻ y, f y ∂μ
  rw [← lintegral_map hf (continuous_const_mul (a : F)).measurable, map_mul_left_eq_inv_distribHaarChar,
    lintegral_smul_measure, haarScale_unit, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_inv (distribHaarChar_pos (A := F) (g := a)).ne']

variable [IsUltrametricDist F]

theorem measurable_haarScale : Measurable (haarScale (F := F)) :=
  measurable_normalizedAbs.ennreal_ofReal

theorem exists_lintegral_diagonal
    [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
    (dt : Measure (diagonal F)) [dt.IsHaarMeasure] :
    ∃ k : ℝ≥0, ∀ f : diagonal F → ℝ≥0∞, Measurable f →
      (∫⁻ t, f t ∂dt) = k * ∫⁻ x, (haarScale x)⁻¹ * f (torusParameter x) ∂μ := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let : MeasurableSpace Fˣ := borel Fˣ
  have : BorelSpace Fˣ := ⟨rfl⟩
  have hv : Topology.IsOpenEmbedding (Units.val : Fˣ → F) := by
    refine ⟨Units.isEmbedding_val₀, ?_⟩
    rw [show range (Units.val : Fˣ → F) = ({0} : Set F)ᶜ by
      ext x
      exact ⟨fun ⟨a,h⟩ => h ▸ a.ne_zero, fun hx => ⟨Units.mk0 x hx,rfl⟩⟩]
    exact isClosed_singleton.isOpen_compl
  have : TotallyDisconnectedSpace Fˣ := hv.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have : LocallyCompactSpace Fˣ := hv.locallyCompactSpace
  have : SecondCountableTopology Fˣ := hv.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace (diagonal F) :=
    diagonalEquiv.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology (diagonal F) :=
    diagonalEquiv.symm.toHomeomorph.isEmbedding.secondCountableTopology
  obtain ⟨w, _, hw, hν⟩ := UnitConjugation.unitHaarDensity hv μ
  let ν := (μ.comap (Units.val : Fˣ → F)).withDensity (fun g => (w g : ℝ≥0∞))
  have : ν.IsHaarMeasure := hν
  have he := Measure.isMulLeftInvariant_eq_smul dt (ν.map diagonalEquiv)
  refine ⟨Measure.haarScalarFactor dt (ν.map diagonalEquiv),fun f hf => ?_⟩
  have hp : (μ.comap (Units.val : Fˣ → F)).map Units.val = μ := by
    rw [hv.measurableEmbedding.map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    have h0 : ∀ᵐ x ∂μ, x ≠ (0 : F) := by simp [ae_iff]
    filter_upwards [h0] with x hx using ⟨Units.mk0 x hx, rfl⟩
  have hr : Measurable (fun x : F => (haarScale x)⁻¹ * f (torusParameter x)) :=
    measurable_haarScale.inv.mul (hf.comp measurable_torusParameter)
  have hi := lintegral_map (μ := μ.comap (Units.val : Fˣ → F)) hr hv.measurableEmbedding.measurable
  rw [hp] at hi
  have hm : Measurable (diagonalEquiv : Fˣ → diagonal F) := diagonalEquiv.continuous.measurable
  conv_lhs => rw [he]
  rw [lintegral_smul_measure, lintegral_map hf hm, hi]
  unfold ν
  rw [lintegral_withDensity_eq_lintegral_mul _ (w.continuous.measurable.coe_nnreal_ennreal)
    (show Measurable (fun a : Fˣ => f (diagonalEquiv a)) from hf.comp hm)]
  rw [ENNReal.smul_def, smul_eq_mul]
  congr 1
  apply lintegral_congr
  intro a
  simp only [Pi.mul_apply]
  rw [hw, haarScale_unit, show torusParameter (a : F) = diagonalEquiv a from
    torusParameter_entry (diagonalEquiv a)]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
