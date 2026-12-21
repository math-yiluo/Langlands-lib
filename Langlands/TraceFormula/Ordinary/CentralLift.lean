import Langlands.TraceFormula.TwistedDiscrete.SelectionFourierCoefficient
import Langlands.Analysis.Local.QuotientMeasure
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Central projection of norm-one tests and their integrated actions -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.QuotientIntegration Langlands.Analysis.OperatorIdeals
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.CentralLift

open TwistedDiscrete

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {Z : Subgroup H}

/-- Translation used before projection, `f_z(x) = f(zx)`. -/
def translate (z : Z) (f : C_c(H, ℂ)) : C_c(H, ℂ) where
  toFun x := f (z.val * x)
  continuous_toFun := f.continuous.comp (continuous_const.mul continuous_id)
  hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft z.val)

variable [MeasurableSpace H] [BorelSpace H]
  (μZ : Measure Z) (ζ : Z →* Circle)

/-- The restriction to the norm-one group of the projected test. -/
def project (f : C_c(H, ℂ)) (x : H) : ℂ :=
  ∫ z : Z, f (z.val * x) * (ζ z : ℂ) ∂μZ

variable [Measure.IsMulRightInvariant μZ]

/-- The central character on the test is the inverse of the spectral character. -/
theorem project_mul (f : C_c(H, ℂ)) (z : Z) (x : H) :
    project μZ ζ f (z.val * x) = (ζ z : ℂ)⁻¹ * project μZ ζ f x := by
  unfold project
  rw [← integral_mul_right_eq_self (μ := μZ) (fun w : Z => f (w.val * x) * (ζ w : ℂ)) z,
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [Subgroup.coe_mul, mul_assoc, map_mul, Circle.coe_mul]
  field_simp

variable (μ : Measure H) [IsFiniteMeasureOnCompacts μ] [SecondCountableTopology H]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ : Representation ℂ H E} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
  (hc : ∀ x, Continuous (fun g => ρ g x))
  (W : Submodule ℂ E) [CompleteSpace W]

/-- Compression of the integrated action on the ambient Hilbert space. -/
def action (f : C_c(H, ℂ)) : W →L[ℂ] W :=
  summandCompression W (integratedOperator μ hρ (fun x => (hc x).aestronglyMeasurable)
    f (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport))

omit [IsTopologicalGroup H] in
private theorem action_apply (f : C_c(H, ℂ)) (v : W) :
    action μ hρ hc W f v = W.orthogonalProjectionOnto (∫ g, f g • ρ g (v : E) ∂μ) := by
  simp only [action, summandCompression, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, integratedOperator_apply]

variable (hZ : Z ≤ Subgroup.center H)
  (hχ : ∀ z : Z, ∀ v ∈ W, ρ z.val v = (ζ z : ℂ) • v)

include hZ hχ in
omit [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  [SecondCountableTopology H] [CompleteSpace E] [CompleteSpace W] in
private theorem scalar_mul (z : Z) (g : H) (v : W) :
    ρ (z.val * g) (v : E) = (ζ z : ℂ) • ρ g (v : E) := by
  rw [← Subgroup.mem_center_iff.mp (hZ z.property) g, map_mul,
    Module.End.mul_apply, hχ z v v.property, map_smul]

include hZ hχ in
/-- Translation multiplies the compressed operator by the inverse character. -/
theorem action_translate [Measure.IsMulLeftInvariant μ] (z : Z) (f : C_c(H, ℂ)) :
    action μ hρ hc W (translate z f) = (ζ z : ℂ)⁻¹ • action μ hρ hc W f := by
  ext1 v
  rw [smul_apply, action_apply, action_apply,
    ← integral_mul_left_eq_self (μ := μ) (fun g => f g • ρ g (v : E)) z.val,
    ← map_smul, ← integral_smul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change f (z.val * g) • ρ g (v : E) = _
  simp only [scalar_mul ζ W hZ hχ]
  rw [smul_comm (ζ z : ℂ)⁻¹, inv_smul_smul₀ (Circle.coe_ne_zero _)]

include hZ hχ in
/-- Translation preserves trace class and multiplies the trace by the inverse character. -/
theorem trace_translate [Measure.IsMulLeftInvariant μ] (z : Z) (f : C_c(H, ℂ))
    (ht : IsTraceClass (action μ hρ hc W f)) :
    IsTraceClass (action μ hρ hc W (translate z f)) ∧
    operatorTrace (action μ hρ hc W (translate z f)) =
      (ζ z : ℂ)⁻¹ * operatorTrace (action μ hρ hc W f) := by
  rw [action_translate ζ μ hρ hc W hZ hχ]
  exact ⟨isTraceClass_smul _ _ ht, operatorTrace_smul _ _ ht⟩

variable [MeasurableSpace (LeftQuotient Z)]
  {ν : Measure (LeftQuotient Z)}

include hZ hχ hc in
omit [CompleteSpace W] [SecondCountableTopology H] in
/-- Compute each matrix coefficient before compression by the Weil formula. -/
theorem inner_integrated (hν : IsCompatible Z μ μZ ν) (f : C_c(H, ℂ)) (v : W) (u : E) :
    Integrable (fun q : LeftQuotient Z => project μZ ζ f q.out *
      inner ℂ u (ρ q.out (v : E))) ν ∧
    inner ℂ u (∫ g, f g • ρ g (v : E) ∂μ) =
      ∫ q : LeftQuotient Z, project μZ ζ f q.out * inner ℂ u (ρ q.out (v : E)) ∂ν := by
  let a := fun g : H => f g * inner ℂ u (ρ g (v : E))
  have ha : Continuous a := f.continuous.mul (continuous_const.inner (hc v))
  have hs : HasCompactSupport a := f.hasCompactSupport.mul_right
  have he : (fun q : LeftQuotient Z => project μZ ζ f q.out * inner ℂ u (ρ q.out (v : E))) =
      quotientAverage Z μZ a := by
    funext q
    conv => rhs; rw [← Quotient.out_eq q, quotientAverage_mk]
    rw [project, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [a, scalar_mul ζ W hZ hχ, inner_smul_right, mul_assoc]
  rw [he]
  refine ⟨hν.averaging_integrable a ha hs, ?_⟩
  have hi : Integrable (fun g => f g • ρ g (v : E)) μ :=
    (f.continuous.smul (hc v)).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
  rw [hν.integral_formula a ha hs, ← integral_inner hi]
  simp only [a, inner_smul_right]

include hZ hχ in
/-- Any two lifts of the same projected test give identical operators. -/
theorem action_eq_of_project_eq (hν : IsCompatible Z μ μZ ν) {f f' : C_c(H, ℂ)}
    (he : project μZ ζ f = project μZ ζ f') :
    action μ hρ hc W f = action μ hρ hc W f' := by
  ext1 v
  rw [action_apply, action_apply]
  congr 1
  apply ext_inner_left ℂ
  intro u
  rw [(inner_integrated μZ ζ μ hc W hZ hχ hν f v u).2,
    (inner_integrated μZ ζ μ hc W hZ hχ hν f' v u).2, he]

end Langlands.TraceFormula.Ordinary.CentralLift
