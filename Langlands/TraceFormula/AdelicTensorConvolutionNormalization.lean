import Langlands.TraceFormula.CompactSmoothAdelicGLTestConvolution
import Langlands.TraceFormula.ArchimedeanCompactPolynomialRankStatement
import Langlands.Analysis.ConvolutionIntegral

/-! # A single adelic convolution with prescribed archimedean Haar measure -/

noncomputable section

universe u

open MeasureTheory
open scoped NNReal
open Langlands.Global Langlands.Hecke

namespace Langlands.TraceFormula

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

set_option hygiene false in
local notation "G" => AdelicGL F n
set_option hygiene false in
local notation "G∞" => InfiniteAdelicGL F n
set_option hygiene false in
local notation "Gf" => FiniteAdelicGL F n
set_option hygiene false in
local notation "A" => ArchimedeanGL.SmoothCompactKernel F n

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace G∞] [BorelSpace G∞]

/-- An archimedean convolution with any chosen Haar measure, tensored with a finite test,
is the adelic convolution of two smooth tensors. The right finite factor stays the given
test. The left finite factor is a compact-open indicator, with a scalar absorbed by the
left archimedean kernel. -/
def AdelicTensorConvolutionNormalizationStatement : Prop :=
  have := ‹BorelSpace G›;
  have := ‹BorelSpace G∞›;
  ∀ (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure G∞) [ν.IsHaarMeasure]
    (a a' : A) (b : CompactFiniteGLTest F n),
    ∃ (U : OpenSubgroup Gf) (hU : IsCompact (U : Set Gf)) (c : ℝ≥0),
      c ≠ 0 ∧
      convolutionIntegral μ
        (adelicTestTensor F n ((c : ℂ) • a) (CompactFiniteGLTest.subgroupIndicator F n U hU))
        (adelicTestTensor F n a' b) =
      fun x => convolutionIntegral ν a.val.val a'.val.val (AdelicGL.infinite F n x) *
        b.val (AdelicGL.finite F n x)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
theorem adelicTensorConvolutionNormalization : AdelicTensorConvolutionNormalizationStatement F n := by
  intro μ _ ν _ a a' b
  obtain ⟨U, hU, hfix⟩ := CompactFiniteGLTest.exists_compactOpen_leftInvariant F n b
  let ν₀ := finiteSliceMeasure F n μ U
  let : ν₀.IsHaarMeasure := isHaarMeasure_finiteSliceMeasure F n μ U hU
  let : SecondCountableTopology G∞ := ArchimedeanUnitary.infiniteGL_secondCountableTopology F n
  let c := Measure.haarScalarFactor ν ν₀
  have hν : ν = c • ν₀ := Measure.isMulLeftInvariant_eq_smul ν ν₀
  have hc : c ≠ 0 := by
    intro hc
    rw [hc, zero_smul] at hν
    exact (isOpen_univ.measure_ne_zero ν Set.univ_nonempty) (by rw [hν]; rfl)
  refine ⟨U, hU, c, hc, ?_⟩
  funext x
  change (∫ y, adelicTestTensor F n ((c : ℂ) • a)
        (CompactFiniteGLTest.subgroupIndicator F n U hU) y *
        adelicTestTensor F n a' b (y⁻¹ * x) ∂μ) = _
  rw [CompactSmoothAdelicGLTest.convolution_tensor_subgroupIndicator F n μ U hU b hfix]
  change (∫ z, ((c : ℂ) * a.val.val z) * a'.val.val (z⁻¹ * AdelicGL.infinite F n x) ∂ν₀) *
      b.val (AdelicGL.finite F n x) = _
  simp_rw [mul_assoc]
  rw [integral_const_mul, convolutionIntegral, hν, integral_smul_nnreal_measure]
  rfl

end Langlands.TraceFormula
