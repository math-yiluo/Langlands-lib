import Langlands.TraceFormula.GeometricKernel.MovingCentre
import Langlands.Analysis.Local.QuotientAverageReal

/-! # The central average along twisted conjugates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open BaseChange GroupScheme Global AdelicGroupPoints RestrictionSplitCentre QuotientIntegration
  Stabilization.TwistedElliptic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {hG : IsConnectedReductive G} {θ : G ≅ G} (T : CentreMeasures hG θ)

local notation "A" => AdelicGroupPoints F G
local notation "Z" => canonicalSubgroup F G
local notation "U" => fixedPositiveCentre θ
local notation "Q" => LeftQuotient (U)
local notation "τ" => adelicPointsIso F θ

attribute [local instance] leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace

/-- Central average using only the fixed positive centre. -/
def CentreMeasures.fixedAverage (f : A → ℂ) (g : A) : ℂ :=
  ∫ u : U, f (u.val.val * g) ∂T.fixed

/-- The multiplier from the positive centre in the twisted orbit map. -/
theorem twistedConj_centre (θ : G ≅ G) (d x : A) (z : Z) :
    (z.val * x)⁻¹ * d * adelicPointsIso F θ (z.val * x) =
      (centreShift θ z).val * (x⁻¹ * d * adelicPointsIso F θ x) := by
  have hw := Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G (map_mem_canonicalSubgroup θ z.property))
  have hi := Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G ((Z).inv_mem z.property))
  rw [map_mul,mul_inv_rev,hi x⁻¹]
  change _ = adelicPointsIso F θ z.val * z.val⁻¹ * _
  have hcomm (g : A) : g * adelicPointsIso F θ z.val = adelicPointsIso F θ z.val * g := hw g
  rw [← mul_assoc _ (adelicPointsIso F θ z.val),hcomm]
  simp only [mul_assoc]

variable {f : AdelicGroupPoints F G → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)

include hf hc in
theorem CentreMeasures.fixed_integrable (g : A) :
    Integrable (fun u : U => f (u.val.val * g)) T.fixed := by
  have := T.haar
  exact (hf.comp ((continuous_subtype_val.comp continuous_subtype_val).mul_const g)).integrable_of_hasCompactSupport
    (hc.comp_isClosedEmbedding ((Homeomorph.mulRight g).isClosedEmbedding.comp
      (isClosed_positiveCentre.isClosedEmbedding_subtypeVal.comp
        (isClosed_fixedPositiveCentre θ).isClosedEmbedding_subtypeVal)))

/-- Fixed central average along an actual moving central class. -/
def CentreMeasures.movingAverage (f : A → ℂ) (g : A) (q : Q) : ℂ :=
  T.fixedAverage f ((centreShift θ q.out).val * g)

private theorem CentreMeasures.quotientAverage_shift (hr : SplitRegular θ)
    (f : A → ℂ) (g : A) (z : Z) :
    letI := T.haar
    letI := fixedCentre_right θ T.fixed
    quotientAverage (U) T.fixed (fun w => f (w.val * g))
      (movingShift hG θ hr (Quotient.mk _ z)) = T.fixedAverage f ((centreShift θ z).val * g) := by
  have := T.haar
  have := fixedCentre_right θ T.fixed
  rw [movingShift_mk,quotientAverage_mk]
  simp only [fixedAverage,Subgroup.coe_mul,mul_assoc]

theorem CentreMeasures.movingAverage_mk (hr : SplitRegular θ) (f : A → ℂ) (g : A) (z : Z) :
    T.movingAverage f g (Quotient.mk _ z) = T.fixedAverage f ((centreShift θ z).val * g) := by
  have := T.haar
  have := fixedCentre_right θ T.fixed
  unfold movingAverage
  rw [← T.quotientAverage_shift hr,← T.quotientAverage_shift hr,Quotient.out_eq]

include hf hc in
/-- The integral over the moving central quotient is absolutely convergent.
Its normalization relative to the average over the entire positive centre
is the inverse absolute determinant. -/
theorem CentreMeasures.integral_movingAverage (hr : SplitRegular θ) (g : A) :
    Integrable (T.movingAverage f g) T.moving ∧
    (∫ q, T.movingAverage f g q ∂T.moving) = ((jacobian θ)⁻¹ : ℝ) * average hG f g := by
  have := T.haar
  have := fixedCentre_right θ T.fixed
  let φ : (Z) → ℂ := fun z => f (z.val * g)
  have hφ : Continuous φ := hf.comp (continuous_subtype_val.mul_const g)
  have hφc : HasCompactSupport φ :=
    hasCompactSupport_subgroup_mul_of_hasCompactSupport (Z) isClosed_positiveCentre f hc g
  let u := quotientAverage (U) T.fixed φ
  have hu : Integrable u T.moving := T.compatible.averaging_integrable φ hφ hφc
  have he : T.movingAverage f g = u ∘ movingShift hG θ hr := by
    funext q
    exact (T.quotientAverage_shift hr f g q.out).symm.trans (by rw [Quotient.out_eq]; rfl)
  have hem : MeasurableEmbedding (movingShift hG θ hr) :=
    (movingShift hG θ hr).toMeasurableEquiv.measurableEmbedding
  rw [he,← hem.integrable_map_iff]
  simp only [Function.comp_apply]
  rw [← hem.integral_map,T.map_movingShift hr,integral_smul_nnreal_measure]
  refine ⟨hu.smul_measure_nnreal,?_⟩
  change ((Real.toNNReal (jacobian θ)⁻¹ : ℝ) • (∫ q, quotientAverage (U) T.fixed φ q ∂T.moving)) = _
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr (jacobian_pos θ hr).le),Complex.real_smul,
    T.compatible.integral_formula φ hφ hφc]
  rfl

include hf in
theorem CentreMeasures.measurable_fixedAverage : Measurable (T.fixedAverage f) := by
  let : LocallyCompactSpace (Z) := (isClosed_positiveCentre (G := G)).locallyCompactSpace
  let : LocallyCompactSpace (U) := (isClosed_fixedPositiveCentre θ).locallyCompactSpace
  let : PolishSpace (Z) := (isClosed_positiveCentre (G := G)).polishSpace
  let : PolishSpace (U) := (isClosed_fixedPositiveCentre θ).polishSpace
  have := T.haar
  have hm : Measurable (fun p : (U) × (A) => f (p.1.val.val * p.2)) :=
    hf.measurable.comp ((measurable_subtype_coe.comp
      (measurable_subtype_coe.comp measurable_fst)).mul measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_left'.measurable

include hf hc in
/-- Absolute bound suitable for integration in a further orbital variable. -/
theorem CentreMeasures.integral_norm_movingAverage_le (hr : SplitRegular θ) (g : A) :
    (∫ q, ‖T.movingAverage f g q‖ ∂T.moving) ≤
      (jacobian θ)⁻¹ * ‖average hG (fun a => (‖f a‖ : ℂ)) g‖ := by
  let F₀ := fun a => (‖f a‖ : ℂ)
  have hf₀ : Continuous F₀ := Complex.continuous_ofReal.comp hf.norm
  have hc₀ : HasCompactSupport F₀ := hc.norm.comp_left Complex.ofReal_zero
  obtain ⟨hi,he⟩ := T.integral_movingAverage hf₀ hc₀ hr g
  calc
    _ ≤ ∫ q, (T.movingAverage F₀ g q).re ∂T.moving := by
      refine integral_mono (T.integral_movingAverage hf hc hr g).1.norm hi.re ?_
      intro q
      let y := (centreShift θ q.out).val * g
      change ‖T.fixedAverage f y‖ ≤ (T.fixedAverage F₀ y).re
      unfold fixedAverage F₀
      rw [integral_complex_ofReal,Complex.ofReal_re]
      exact norm_integral_le_integral_norm _
    _ = (∫ q, T.movingAverage F₀ g q ∂T.moving).re := integral_re hi
    _ ≤ ‖∫ q, T.movingAverage F₀ g q ∂T.moving‖ := Complex.re_le_norm _
    _ = _ := by
      rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (jacobian_pos θ hr))]

end Langlands.TraceFormula.GeometricKernel.Adelic
