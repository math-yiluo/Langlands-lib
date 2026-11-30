import Langlands.Analysis.Local.CompactQuotientSmoothTraceClassReduction
import Langlands.Global.ArchimedeanGLDixmierMalliavin
import Langlands.Representation.Unitary.IntegratedConvolutionProof
import Langlands.TraceFormula.ArchimedeanCompactPolynomialRankStatement

/-! # Convolution reduction of archimedean trace class -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.TraceFormula.ArchimedeanUnitary

open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Archimedean
open Langlands.Analysis Langlands.Analysis.OperatorIdeals

universe uF uE

section IntegratedKernel

variable {F : Type uF} [Field F] [NumberField F] {n : ℕ}
  {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "G" => InfiniteAdelicGL F n

variable [MeasurableSpace (InfiniteAdelicGL F n)] [hB : BorelSpace (InfiniteAdelicGL F n)]
  (μ : Measure (InfiniteAdelicGL F n)) [hμ : μ.IsHaarMeasure]
  (π : InfiniteAdelicGL F n →* (E →L[ℂ] E)) (hπ : IsUnitaryRepresentation π)

include hπ in
omit [NumberField F] [CompleteSpace E] [MeasurableSpace G] hB in
private theorem norm_apply (g : G) (x : E) : ‖π g x‖ = ‖x‖ :=
  (LinearMap.norm_map_iff_inner_map_map (π g)).mpr (hπ.2 g) x

include hB hπ in
omit [CompleteSpace E] hμ in
private theorem orbit_measurable (x : E) : AEStronglyMeasurable (fun g => π g x) μ := by
  let : SecondCountableTopology G := infiniteGL_secondCountableTopology F n
  exact (hπ.1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable

include hB hμ in
private theorem kernel_integrable (f : SmoothCompactKernel F n) : Integrable f.val.val μ :=
  (Langlands.Global.ArchimedeanGL.continuous F n f.val).integrable_of_hasCompactSupport f.property

/-- The bounded Bochner integral for a smooth compact weight and a unitary action. -/
def integratedKernel (f : SmoothCompactKernel F n) : E →L[ℂ] E :=
  integratedIsometricAction μ π (norm_apply π hπ) (orbit_measurable μ π hπ)
    f.val.val (kernel_integrable μ f)

/-- The integrated kernel satisfies the prescribed vectorwise integral formula. -/
theorem integratedKernel_isIntegratedOperator (f : SmoothCompactKernel F n) :
    IsIntegratedOperator μ π f (integratedKernel μ π hπ f) := fun _ => rfl

/-- Hilbert–Schmidt smoothing on all smooth compact weights implies trace-class
smoothing, by finite convolution factorization. -/
theorem integratedKernel_isTraceClass_of_isHilbertSchmidt
    (hS : ∀ f : SmoothCompactKernel F n, IsHilbertSchmidt (integratedKernel μ π hπ f))
    (f : SmoothCompactKernel F n) : IsTraceClass (integratedKernel μ π hπ f) := by
  let : SecondCountableTopology G := infiniteGL_secondCountableTopology F n
  obtain ⟨m, φ, ψ, _, hsum⟩ := SmoothCompactKernel.exists_eq_sum_convolution F n μ
    (U := Set.univ) Filter.univ_mem f
  let w (i : Fin m) : G → ℂ := fun g => ∫ y, (φ i).val.val y * (ψ i).val.val (y⁻¹ * g) ∂μ
  have hw (i : Fin m) : ∃ (hi : Integrable (w i) μ),
      IsTraceClass (integratedIsometricAction μ π (norm_apply π hπ)
        (orbit_measurable μ π hπ) (w i) hi) := by
    obtain ⟨hi, he⟩ := integratedActionConvolution G E μ π (norm_apply π hπ)
      (orbit_measurable μ π hπ) (φ i).val.val (ψ i).val.val
      (kernel_integrable μ (φ i)) (kernel_integrable μ (ψ i))
    refine ⟨hi, ?_⟩
    rw [show integratedIsometricAction μ π (norm_apply π hπ) (orbit_measurable μ π hπ)
      (w i) hi = (integratedKernel μ π hπ (φ i)).comp (integratedKernel μ π hπ (ψ i)) from he]
    exact hilbertSchmidtProductTraceClass E E _ _ (hS (ψ i)) (hS (φ i))
  obtain ⟨hs, ht⟩ := exists_isTraceClass_integratedIsometricAction_finsetSum μ π
    (norm_apply π hπ) (orbit_measurable μ π hπ) Finset.univ w fun i _ => hw i
  have hf : f.val.val = ∑ i, w i := by
    funext g
    rw [Finset.sum_apply]
    exact hsum g
  change IsTraceClass (integratedIsometricAction μ π (norm_apply π hπ)
    (orbit_measurable μ π hπ) f.val.val (kernel_integrable μ f))
  rwa [integratedIsometricAction_congr μ π (norm_apply π hπ)
    (orbit_measurable μ π hπ) hf (kernel_integrable μ f) hs]

end IntegratedKernel

end Langlands.TraceFormula.ArchimedeanUnitary
