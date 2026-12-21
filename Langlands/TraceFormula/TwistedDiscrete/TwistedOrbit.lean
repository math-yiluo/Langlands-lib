import Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
import Langlands.Global.AdelicRightConvolutionDifferentiation

/-! # Differentiating orbits of frequency-twisted adelic test operators -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj Manifold
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Geometry.Manifold InfiniteAdelicGroupPoints

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open SelectedFourier

universe u v

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
local notation "H" => AdelicGroupPoints F G
local notation "H∞" => InfiniteAdelicGroupPoints F G
local notation "μ" => (Measure.haar : Measure H)

/-- The positive right directional derivative on an infinite adelic slice. -/
def orbitD (hs : SmoothOfRelativeDimension d G.X.hom) (X : smoothModel F d)
    (f : H∞ → ℂ) : H∞ → ℂ := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  exact groupDirectionalValue 𝓘(ℝ, smoothModel F d) X f

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
  (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
  {χ : AdelicGroupPoints F G →* Circle} (hχ : AEStronglyMeasurable (fun g => (χ g : ℂ)) Measure.haar) (z : ℂ)

/-- The matrix coefficient of the archimedean orbit twisted by the parameter character. -/
def twistedOrbit (ρ : Representation ℂ H E) (χ : H →* Circle) (y v : E) (a : H∞) : ℂ :=
  (χ (ofInfinite F G a) : ℂ) * inner ℂ y (ρ (ofInfinite F G a) v)

/-- A shift of the test by `χ` and by a scalar that includes the normalization at the origin. -/
def shiftedAction {f : H → ℂ} (hf : Integrable f μ) : E →L[ℂ] E :=
  integratedOperator μ hρ hm (shift χ z f) (integrable_shift z hχ hf)

private theorem conv_eq_twistedOrbit {f : H → ℂ} (hf : Integrable f μ) (y v : E) {c : H → ℂ}
    (hc : shift χ z (fun g => inner ℂ y (ρ g v)) =ᵐ[μ] c) (a : H∞) :
    rightConvolution F G f c (pair F G a 1) =
      twistedOrbit ρ χ y (shiftedAction hρ hm hχ z hf v) a := by
  let t := ofInfinite F G a
  have hi : Integrable (fun g => shift χ z f g • ρ g v) μ := by
    have hh := integrable_shift z hχ hf
    apply (hh.norm.mul_const ‖v‖).mono' (hh.aestronglyMeasurable.smul (hm v))
    apply Filter.Eventually.of_forall
    intro g
    change ‖shift χ z f g • ρ g v‖ ≤ ‖shift χ z f g‖ * ‖v‖
    rw [norm_smul, hρ]
  let L := (innerSL ℂ y).comp (boundedAction ρ hρ t)
  rw [rightConvolution, ← ofInfinite_eq_pair, twistedOrbit, shiftedAction, integratedOperator_apply]
  change _ = (χ t : ℂ) * L (∫ g, shift χ z f g • ρ g v ∂μ)
  rw [← L.integral_comp_comm hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(measurePreserving_mul_left μ t).quasiMeasurePreserving.ae_eq_comp hc]
    with g hg
  change shift χ z (fun b => inner ℂ y (ρ b v)) (t * g) = c (t * g) at hg
  change f g * c (t * g) = _
  rw [← hg, map_smul, smul_eq_mul]
  simp only [shift, L, ContinuousLinearMap.comp_apply, boundedAction_apply, innerSL_apply_apply,
    map_mul, Circle.coe_mul, Module.End.mul_apply]
  ring

include hρ hm hχ in
omit [CompleteSpace E] in
private theorem exists_measurable_coefficient (y v : E) :
    ∃ c : H → ℂ, Measurable c ∧ LocallyIntegrable c μ ∧
      shift χ z (fun g => inner ℂ y (ρ g v)) =ᵐ[μ] c := by
  let c := shift χ z (fun g => inner ℂ y (ρ g v))
  have hc : AEStronglyMeasurable c μ :=
    (aestronglyMeasurable_const.mul hχ).mul
      ((hm v).const_inner : AEStronglyMeasurable (fun g => inner ℂ y (ρ g v)) μ)
  refine ⟨hc.mk c, hc.stronglyMeasurable_mk.measurable, ?_, hc.ae_eq_mk⟩
  apply locallyIntegrable_iff.mpr
  intro K hK
  have hi : IntegrableOn (fun _ => ‖z‖ * (‖y‖ * ‖v‖)) K μ :=
    integrableOn_const hK.measure_lt_top.ne
  apply hi.mono' hc.stronglyMeasurable_mk.aestronglyMeasurable
  filter_upwards [ae_restrict_of_ae hc.ae_eq_mk] with g hg
  rw [← hg]
  unfold c
  rw [norm_shift]
  exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (by rw [hρ])) (norm_nonneg _)

/-- Differentiation of the twisted matrix coefficient at every archimedean point
moves the derivative onto the unshifted test function. -/
theorem orbitD_shiftedAction (hs : SmoothOfRelativeDimension d G.X.hom) (X : smoothModel F d)
    {f : H → ℂ} (hf : IsAdelicTestFunction F G f) (y v : E) :
    orbitD hs X (twistedOrbit ρ χ y (shiftedAction hρ hm hχ z
      (hf.1.1.integrable_of_hasCompactSupport hf.2.1) v)) =
      twistedOrbit ρ χ y (shiftedAction hρ hm hχ z
        ((rightConvolutionKernelDerivative_isTestFunction hs X hf).1.1.1.integrable_of_hasCompactSupport
          (rightConvolutionKernelDerivative_isTestFunction hs X hf).1.2.1) v) := by
  obtain ⟨c, hc, hi, he⟩ := exists_measurable_coefficient hρ hm hχ z y v
  have hD := (adelicRightConvolutionDifferentiation F G d hs f c hf hc hi).2.2
  have hd := (rightConvolutionKernelDerivative_isTestFunction hs X hf).1
  rw [← funext (conv_eq_twistedOrbit hρ hm hχ z
      (hf.1.1.integrable_of_hasCompactSupport hf.2.1) y v he),
    ← funext (conv_eq_twistedOrbit hρ hm hχ z
      (hd.1.1.integrable_of_hasCompactSupport hd.2.1) y v he)]
  exact funext fun a => hD X a 1

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
