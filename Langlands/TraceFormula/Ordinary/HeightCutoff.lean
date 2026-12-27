import Langlands.TraceFormula.Ordinary.FullAxes
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Normalizing the ambient height transform at zero -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000

open MeasureTheory Langlands.GMFamily
open scoped Classical RealInnerProductSpace FourierTransform SchwartzMap CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary

section Fourier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (b : ContDiffBump (0 : E))

/-- Fourier transform with the positive sign of the twisting character. -/
def heightTransform (ξ : E) : ℂ :=
  ∫ Y : E, (Circle.exp ⟪ξ, (2 * Real.pi) • Y⟫ : ℂ) * (b Y : ℂ)

theorem heightTransform_inversion :
    Integrable (heightTransform b) ∧ ∫ ξ, heightTransform b ξ = 1 := by
  have hb : HasCompactSupport (fun x => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  let g : 𝓢(E, ℂ) := hb.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have he : heightTransform b = fun x => (𝓕⁻ g : 𝓢(E, ℂ)) x := by
    funext ξ
    rw [heightTransform, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
    dsimp only
    rw [real_inner_smul_right, real_inner_comm Y ξ, Circle.coe_exp]
    rfl
  rw [he]
  refine ⟨(𝓕⁻ g : 𝓢(E, ℂ)).integrable, ?_⟩
  have hi : (𝓕 (𝓕⁻ g) : 𝓢(E, ℂ)) 0 = g 0 :=
    DFunLike.congr_fun (FourierTransform.fourier_fourierInv_eq g) (0 : E)
  rw [SchwartzMap.fourier_coe, Real.fourier_eq'] at hi
  have h0 : g 0 = 1 := by
    change (b 0 : ℂ) = 1
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]
  simpa [h0] using hi

end Fourier

namespace LeviInputs.Level.OutsideData.FullAxes

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  OutsideData.normed OutsideData.inner OutsideData.finite OutsideData.measurable OutsideData.borel

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {D : OutsideData C}
  {H : D.HeightPairing} {W : L.SpectralOperators.{0,v}} (X : D.FullAxes H W) (N : S.Levi)

/-- Height coordinates dual to the full ambient twist axis. -/
abbrev Height := ↥(D.a N ⊓ X.zᗮ)

variable (b : ContDiffBump (0 : X.Height N))

/-- Scalar obtained by extending a test in the ambient height direction. -/
def cutoff (τ : L.Twists N) : ℂ := heightTransform b (X.chart N τ)

theorem cutoff_integrable : Integrable (X.cutoff N b) (W.dξ N) :=
  ((X.normalized N).integrable_comp_emb (X.chart N).measurableEmbedding).mpr
    (heightTransform_inversion b).1

theorem integral_cutoff : (∫ τ, X.cutoff N b τ ∂W.dξ N) = 1 :=
  ((X.normalized N).integral_comp (X.chart N).measurableEmbedding (heightTransform b)).trans
    (heightTransform_inversion b).2

/-- Section of the ambient height map in coordinates scaled to the positive
Fourier character. -/
structure HeightSection where
  point : X.Height N →
    PlacesPoints F (B.group N).G (L.atLevi N).V
  height : ∀ Y, H.height N (point Y) = (2 * Real.pi) • Y.val

variable {X N} (s : X.HeightSection N)

theorem HeightSection.twist (τ : L.Twists N) (Y : X.Height N) (x : L.domain N) :
    L.twist N τ (s.point Y * x.val) = Circle.exp ⟪X.chart N τ, (2 * Real.pi) • Y⟫ := by
  rw [map_mul, L.twist_trivial, mul_one, X.eval, s.height]
  rfl

/-- Split the two integrations for a product extension. The inner integral is
already on the quotient by the local centre. -/
theorem HeightSection.integral {Q : Type*} [MeasurableSpace Q] (ν : Measure Q)
    (x : Q → L.domain N) (c : Q → ℂ) (τ : L.Twists N) :
    (∫ Y : X.Height N, ∫ q, (L.twist N τ (s.point Y * (x q).val) : ℂ) *
        (b Y : ℂ) * c q ∂ν) = X.cutoff N b τ * ∫ q, c q ∂ν := by
  simp_rw [s.twist, integral_const_mul]
  rw [integral_mul_const]
  rfl

end LeviInputs.Level.OutsideData.FullAxes
end Langlands.TraceFormula.Ordinary
