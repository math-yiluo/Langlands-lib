import Langlands.TraceFormula.Ordinary.WeightedFourier
import Langlands.Analysis.OperatorTraceIsometry
import Langlands.Analysis.TracePairingBound

/-! # Operator traces and estimates on a regular contour -/

noncomputable section
set_option autoImplicit false

open Langlands.Analysis.OperatorIdeals MeasureTheory
open scoped InnerProductSpace

namespace Langlands.TraceFormula.Ordinary

universe u v w

/-- The operators at one point of a regular contour. The action is that of
an extended test on the induced space, and the weight acts on this space. -/
structure WeightedOperators (V : Type v) [AddCommGroup V] [Module ℂ V] where
  space : Type u
  [normed : NormedAddCommGroup space]
  [innerSpace : InnerProductSpace ℂ space]
  [complete : CompleteSpace space]
  action : V →ₗ[ℂ] (space →L[ℂ] space)
  traceClass : ∀ f, IsTraceClass (action f)
  weight : space →L[ℂ] space

attribute [instance] WeightedOperators.normed WeightedOperators.innerSpace WeightedOperators.complete

namespace WeightedOperators

variable {V : Type v} [AddCommGroup V] [Module ℂ V] (T : WeightedOperators.{u} V)

theorem traceClass_comp (f : V) : IsTraceClass (T.weight ∘L T.action f) :=
  isTraceClass_postcomp _ _ (T.traceClass f)

/-- Trace of the weighted action, before integration over twists. -/
def trace : V →ₗ[ℂ] ℂ where
  toFun f := operatorTrace (T.weight ∘L T.action f)
  map_add' f g := by
    rw [map_add, ContinuousLinearMap.comp_add]
    exact operatorTrace_add _ _ (T.traceClass_comp f) (T.traceClass_comp g)
  map_smul' c f := by
    rw [map_smul, ContinuousLinearMap.comp_smul, RingHom.id_apply]
    exact operatorTrace_smul c _ (T.traceClass_comp f)

theorem trace_apply (f : V) : T.trace f = operatorTrace (T.weight ∘L T.action f) := rfl

theorem trace_unweighted (h : T.weight = ContinuousLinearMap.id ℂ T.space) (f : V) :
    T.trace f = operatorTrace (T.action f) := by rw [trace_apply, h, ContinuousLinearMap.id_comp]

theorem trace_conj (U : WeightedOperators.{w} V) (e : T.space ≃ₗᵢ[ℂ] U.space)
    (hW : U.weight = isometryConj e T.weight)
    (ha : ∀ f, U.action f = isometryConj e (T.action f)) : U.trace = T.trace := by
  ext f
  rw [trace_apply, hW, ha, ← isometryConj_comp,
    operatorTrace_isometryConj _ _ (T.traceClass_comp f), trace_apply]

theorem norm_trace_le (f : V) {c : ℝ} (hc : HasTracePairingBound (T.action f) c) :
    ‖T.trace f‖ ≤ ‖T.weight‖ * c := hc.2.2 T.weight

section Frequency

variable {A : Type*} [MeasurableSpace A] {d : Measure A} (R : A → WeightedOperators.{u} V)

/-- A countable set of measurable diagonal entries suffices, also for
spaces varying with the frequency. -/
theorem measurable_trace {ι : Type*} [Countable ι] (b : ∀ x, HilbertBasis ι ℂ (R x).space)
    (f : V) (hm : ∀ i, AEStronglyMeasurable
      (fun x => ⟪b x i, (R x).weight ((R x).action f (b x i))⟫_ℂ) d) :
    AEStronglyMeasurable (fun x => (R x).trace f) d := by
  have he (x : A) : (R x).trace f = ∑' i, ⟪b x i, (R x).weight ((R x).action f (b x i))⟫_ℂ :=
    (operatorTraceBasis _ _ _ (b x) ((R x).traceClass_comp f)).2
  simp_rw [he]
  exact AEStronglyMeasurable.tsum hm

end Frequency

open WeightedFourier

variable {M : Type*} [Group M] {E : Type*} [AddCommGroup E] [TopologicalSpace E]
  (H : M →* Multiplicative E) (Z : Subgroup M) [MeasurableSpace (Axis H Z)]
  (dξ : Measure (Axis H Z)) (R : Axis H Z → WeightedOperators.{u} V)

omit [MeasurableSpace (Axis H Z)] in
theorem continuous_phase (X : Heights H) : Continuous (phase H Z X) := by
  have he : Continuous fun ξ : (ModCentre H Z →ₜ* Circle) => ξ (QuotientGroup.mk X) :=
    continuous_eval_const _
  exact (continuous_subtype_val.comp he).inv₀ (fun ξ => Circle.coe_ne_zero _)

omit [MeasurableSpace (Axis H Z)] in
theorem norm_integrand_le (X : Heights H) (f : V) (ξ : Axis H Z) {c : ℝ}
    (hc : HasTracePairingBound ((R ξ).action f) c) :
    ‖(R ξ).trace f * phase H Z X ξ‖ ≤ ‖(R ξ).weight‖ * c := by
  rw [norm_mul, norm_phase, mul_one]
  exact (R ξ).norm_trace_le f hc

theorem integrable_mul_phase [OpensMeasurableSpace (Axis H Z)] (X : Heights H)
    {j : Axis H Z → ℂ} (hi : Integrable j dξ) :
    Integrable (fun ξ => j ξ * phase H Z X ξ) dξ := by
  refine hi.norm.mono' (hi.aestronglyMeasurable.mul
    (continuous_phase H Z X).aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
  simp only [norm_mul, norm_phase, mul_one, le_refl]

theorem continuous_coefficient [OpensMeasurableSpace (Axis H Z)]
    [FirstCountableTopology (Heights H)] {j : Axis H Z → ℂ} (hi : Integrable j dξ) :
    Continuous (fun X => coefficient H Z dξ X j) := by
  refine continuous_of_dominated (fun X => (integrable_mul_phase H Z dξ X hi).1)
    (fun X => ae_of_all _ fun ξ => ?_) hi.norm (ae_of_all _ fun ξ => ?_)
  · simp only [norm_mul, norm_phase, mul_one, le_refl]
  · exact continuous_const.mul
      ((continuous_subtype_val.comp (ξ.continuous.comp QuotientGroup.continuous_mk)).inv₀
        (fun _ => Circle.coe_ne_zero _))

theorem integrable_trace [OpensMeasurableSpace (Axis H Z)] (X : Heights H) (f : V)
    (hm : AEStronglyMeasurable (fun ξ => (R ξ).trace f) dξ)
    {c : Axis H Z → ℝ} (hc : ∀ᵐ ξ ∂dξ, HasTracePairingBound ((R ξ).action f) (c ξ))
    (hi : Integrable (fun ξ => ‖(R ξ).weight‖ * c ξ) dξ) :
    Integrable (fun ξ => (R ξ).trace f * phase H Z X ξ) dξ := by
  refine hi.mono' (hm.mul (continuous_phase H Z X).aestronglyMeasurable) ?_
  exact hc.mono fun ξ h => norm_integrand_le H Z R X f ξ h

/-- An absolute bound uniform in the height. -/
theorem norm_coefficient_le (X : Heights H) (f : V) {c : Axis H Z → ℝ}
    (hc : ∀ᵐ ξ ∂dξ, HasTracePairingBound ((R ξ).action f) (c ξ))
    (hi : Integrable (fun ξ => ‖(R ξ).weight‖ * c ξ) dξ) :
    ‖coefficient H Z dξ X (fun ξ => (R ξ).trace f)‖ ≤ ∫ ξ, ‖(R ξ).weight‖ * c ξ ∂dξ :=
  norm_integral_le_of_norm_le hi (hc.mono fun ξ h => norm_integrand_le H Z R X f ξ h)

/-- The linear Fourier coefficient for an integrable regular family. -/
def regular (X : Heights H)
    (hi : ∀ f, Integrable (fun ξ => (R ξ).trace f * phase H Z X ξ) dξ) : V →ₗ[ℂ] ℂ :=
  linearCoefficient H Z dξ X (fun ξ => (R ξ).trace) hi

theorem regular_one (hi : ∀ f, Integrable (fun ξ => (R ξ).trace f * phase H Z 1 ξ) dξ) (f : V) :
    regular H Z dξ R 1 hi f = ∫ ξ, operatorTrace ((R ξ).weight ∘L (R ξ).action f) ∂dξ :=
  coefficient_one H Z dξ (fun ξ => (R ξ).trace f)

end WeightedOperators
end Langlands.TraceFormula.Ordinary
