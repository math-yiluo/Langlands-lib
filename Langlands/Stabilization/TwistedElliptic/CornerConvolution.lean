import Langlands.Representation.Hecke.UnimodularStar
import Langlands.Representation.Unitary.IntegratedConvolutionProof
import Langlands.TraceFormula.LowerArchimedeanPositivityOperators

/-! # Integrating a Hecke corner in one factor of a product -/

noncomputable section

open MeasureTheory Filter

namespace Langlands.Analysis

open Hecke.HeckeAlgebra HarmonicAnalysis

universe u v z

variable {G : Type u} [Group G] [MeasurableSpace G]
  {L : Type v} [Group L] [MeasurableSpace L]
  {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [Group L] in
private theorem exchange_shift (μ : Measure G) (ν : Measure L) [SFinite μ] [SFinite ν]
    (π : G →* (H →L[ℂ] H)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    (hm : ∀ x, StronglyMeasurable (fun g => π g x)) (x : H)
    (b : L → ℂ) (hb : Integrable b ν) (hb' : Measurable b)
    (f : G → ℂ) (hf : Integrable f μ) (hf' : Measurable f)
    (τ : L → G → G) (hτ : Measurable (Function.uncurry τ))
    (hp : ∀ l, MeasurePreserving (τ l) μ μ) (he : ∀ l, MeasurableEmbedding (τ l)) :
    (∫ g, (∫ l, b l * f (τ l g) ∂ν) • π g x ∂μ) =
      ∫ l, ∫ g, (b l * f (τ l g)) • π g x ∂μ ∂ν := by
  let k := fun p : L × G => b p.1 * f (τ p.1 p.2)
  have hk : Integrable k (ν.prod μ) := by
    have hkm : Measurable k := (hb'.comp measurable_fst).mul (hf'.comp hτ)
    refine (integrable_prod_iff hkm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun l =>
        ((hp l).integrable_comp_of_integrable hf).const_mul (b l)
    · have eq (l : L) : (∫ g, ‖k (l,g)‖ ∂μ) = ‖b l‖ * ∫ g, ‖f g‖ ∂μ := by
        simp only [k, norm_mul, integral_const_mul]
        rw [(hp l).integral_comp (he l) (fun g => ‖f g‖)]
      simp_rw [eq]
      exact hb.norm.mul_const _
  have hi : Integrable (fun p : L × G => k p • π p.2 x) (ν.prod μ) := by
    refine (hk.norm.mul_const ‖x‖).mono'
      (hk.aestronglyMeasurable.smul ((hm x).comp_measurable measurable_snd).aestronglyMeasurable)
      (Eventually.of_forall fun p => ?_)
    rw [norm_smul, hn]
  rw [integral_integral_swap (f := fun l g => (b l * f (τ l g)) • π g x) hi]
  exact integral_congr_ae (Eventually.of_forall fun g =>
    integral_smul_const (fun l => b l * f (τ l g)) (π g x) |>.symm)

variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
  [TopologicalSpace L] [IsTopologicalGroup L] [SecondCountableTopology L] [BorelSpace L]

/-- An integrated action on the ambient group and the action of a local
factor give both module laws for a tensor with a fixed away factor. -/
theorem exists_corner_convolution (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    [SFinite μ] (ν : Measure L) [ν.IsHaarMeasure] [ν.IsInvInvariant] [SFinite ν]
    (π : G →* (H →L[ℂ] H)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    (hm : ∀ x, StronglyMeasurable (fun g => π g x))
    (j : L →ₜ* G) (p : G →ₜ* L) (hj : ∀ l, p (j l) = l)
    (w : G → ℂ) (hw : Continuous w) (hi : ∀ g l, w (j l * g) = w g ∧ w (g * j l) = w g)
    (K : OpenSubgroup L) (hK : IsCompact (K : Set L))
    (hc : ∀ b : Corner ν K hK, HasCompactSupport (fun g => w g * b (p g))) :
    ∃ R T : Corner ν K hK → H →L[ℂ] H,
      (∀ b, R (star b) = star (R b) ∧ ‖R b‖ ≤ ∫ l, ‖b l‖ ∂ν) ∧
      (∀ b c, R (b * c) = R b * R c ∧ T (b * c) = T b * R c ∧ T (b * c) = R b * T c) ∧
      ∀ (b : Corner ν K hK) (hf : Integrable (fun g => w g * b (p g)) μ),
        T b = integratedIsometricAction μ π hn (fun x => (hm x).aestronglyMeasurable)
          (fun g => w g * b (p g)) hf := by
  let ρ := π.comp j.toMonoidHom
  have hρ : ∀ l x, ‖ρ l x‖ = ‖x‖ := fun l x => hn (j l) x
  have hρm : ∀ x, AEStronglyMeasurable (fun l => ρ l x) ν := fun x =>
    ((hm x).comp_measurable j.continuous.measurable).aestronglyMeasurable
  have hπm : ∀ x, AEStronglyMeasurable (fun g => π g x) μ := fun x => (hm x).aestronglyMeasurable
  let f := fun (b : Corner ν K hK) g => w g * b (p g)
  have hb (b : Corner ν K hK) : Continuous (b : L → ℂ) :=
    (toTestFunction ν (Corner.toHeckeAlgebra ν K hK b)).locallyConstant.continuous
  have hbi (b : Corner ν K hK) : Integrable b ν :=
    (hb b).integrable_of_hasCompactSupport
      (toTestFunction ν (Corner.toHeckeAlgebra ν K hK b)).hasCompactSupport
  have hf (b : Corner ν K hK) : Continuous (f b) := hw.mul ((hb b).comp p.continuous)
  have hfi (b : Corner ν K hK) := (hf b).integrable_of_hasCompactSupport (μ := μ) (hc b)
  let R := fun (b : Corner ν K hK) => integratedIsometricAction ν ρ hρ hρm b (hbi b)
  let T := fun (b : Corner ν K hK) => integratedIsometricAction μ π hn hπm (f b) (hfi b)
  refine ⟨R, T, fun b => ⟨?_, integratedIsometricAction_norm_le ν ρ hρ hρm b (hbi b)⟩,
    fun b c => ⟨?_, ?_, ?_⟩, fun _ _ => rfl⟩
  · rw [ContinuousLinearMap.star_eq_adjoint]
    exact TraceFormula.integratedIsometricAction_conjInv ν ρ hρ hρm b (hbi b) (hbi (star b))
  · exact (integratedActionConvolution L H ν ρ hρ hρm b c (hbi b) (hbi c)).choose_spec
  · have hconv (g : G) : f (b * c) g = ∫ l, c l * f b (g * (j l)⁻¹) ∂ν := by
      rw [← integral_inv_eq_self (fun l => c l * f b (g * (j l)⁻¹)) ν,
        ← integral_mul_left_eq_self (fun l => c l⁻¹ * f b (g * (j l⁻¹)⁻¹)) (p g)⁻¹]
      change w g * (∫ l, b l * c (l⁻¹ * p g) ∂ν) = _
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun l => ?_
      simp only [f, ← map_inv j, inv_inv, map_mul p, hj, (hi g _).2, mul_inv_rev,
        mul_inv_cancel_left]
      ring
    refine ContinuousLinearMap.ext fun x => ?_
    change (∫ g, f (b * c) g • π g x ∂μ) = T b (R c x)
    simp_rw [hconv]
    rw [exchange_shift μ ν π hn hm x c (hbi c) (hb c).measurable (f b) (hfi b)
      (hf b).measurable (fun l g => g * (j l)⁻¹)
      (measurable_snd.mul (j.continuous.measurable.comp measurable_fst).inv)
      (fun l => measurePreserving_mul_right μ _) (fun l => (MeasurableEquiv.mulRight _).measurableEmbedding)]
    change _ = T b (∫ l, c l • ρ l x ∂ν)
    rw [← (T b).integral_comp_comm (isometricActionIntegrand_integrable ν ρ hρ hρm _ (hbi c) x)]
    refine integral_congr_ae (Eventually.of_forall fun l => ?_)
    dsimp only
    rw [← integral_mul_right_eq_self (fun g => (c l * f b (g * (j l)⁻¹)) • π g x) (j l)]
    change _ = ∫ g, f b g • π g (c l • π (j l) x) ∂μ
    simp only [mul_inv_cancel_right, map_mul, mul_apply_eq_comp, map_smul, mul_smul,
      smul_comm (c l)]
  · have hconv (g : G) : f (b * c) g = ∫ l, b l * f c ((j l)⁻¹ * g) ∂ν := by
      change w g * (∫ l, b l * c (l⁻¹ * p g) ∂ν) = _
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun l => ?_
      simp only [f, ← map_inv j, map_mul p, hj, (hi g _).1]
      ring
    refine ContinuousLinearMap.ext fun x => ?_
    change (∫ g, f (b * c) g • π g x ∂μ) = ∫ l, b l • π (j l) (T c x) ∂ν
    simp_rw [hconv]
    rw [exchange_shift μ ν π hn hm x b (hbi b) (hb b).measurable (f c) (hfi c)
      (hf c).measurable (fun l g => (j l)⁻¹ * g)
      ((j.continuous.measurable.comp measurable_fst).inv.mul measurable_snd)
      (fun l => measurePreserving_mul_left μ _) (fun l => (MeasurableEquiv.mulLeft _).measurableEmbedding)]
    refine integral_congr_ae (Eventually.of_forall fun l => ?_)
    dsimp only
    rw [← integral_mul_left_eq_self (fun g => (b l * f c ((j l)⁻¹ * g)) • π g x) (j l)]
    change _ = b l • π (j l) (∫ g, f c g • π g x ∂μ)
    simp only [inv_mul_cancel_left, map_mul, mul_apply_eq_comp, mul_smul,
      ← (π (j l)).integral_comp_comm (isometricActionIntegrand_integrable μ π hn hπm _ (hfi c) x),
      ← integral_smul, map_smul]

end Langlands.Analysis
