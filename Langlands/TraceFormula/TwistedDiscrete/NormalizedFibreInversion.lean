import Langlands.TraceFormula.TwistedDiscrete.BoundedTwistEstimate

/-! # Normalized trace inversion on all fixed-height fibres -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj FourierTransform RealInnerProductSpace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula.L2Factorization

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi InfiniteAdelicGroupPoints

universe u v w r

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {J : Type w} {B : Datum hG A}
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
  (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
  (U : E →L[ℂ] E) (f : CompactTest F G) (S : Slice B) (hz : ∀ x y, ρ (B.lift x) y = y)
  (hs : SmoothOfRelativeDimension d G.X.hom)
  (W : J → Submodule ℂ E) [∀ j, CompleteSpace (W j)]

theorem Slice.continuousAt_fibre (X : A) :
    ∀ᵐ g ∂S.measure, ContinuousAt (fun a => B.splitTest f.val (g, a)) X :=
  Filter.Eventually.of_forall fun _ =>
    ((B.continuous_splitTest f.property.1.1).comp (continuous_const.prodMk continuous_id)).continuousAt

include hs in
theorem Slice.integrable_fibre (X : A) :
    Integrable (fun g => B.splitTest f.val (g, X)) S.measure :=
  integrable_slice S.measure (S.integrable_splitTest f.integrable)
    (S.fourierRegular_of_adelicSmooth hs f.property.1 f.property.2.1).1 (S.continuousAt_fibre f X)

/-- Integrate the normalized test on the fibre at `X` and compress after applying
`U` to the input. The fixed central lift contributes trivially to the action. -/
def Slice.fibreTest (j : J) (X : A) : W j →L[ℂ] W j :=
  summandCompression (W j) (integratedOperator S.measure hρ (S.orbit hm hz)
    (fun g => B.splitTest f.val (g, X)) (S.integrable_fibre f hs X) ∘L U)

/-- Fourier inversion for the matrix entries, in the phase convention of
`coefficient`. The order of the two real inner product arguments is immaterial. -/
theorem Slice.inner_fibreTest (j : J) (X : A) (y x : W j) :
    inner ℂ y (S.fibreTest hρ hm U f hz hs W j X x) =
      ∫ p, (𝐞 ⟪X, p⟫ : ℂ) * inner ℂ y (boundedTest hρ hm U f B W j p x) := by
  have hr := S.fourierRegular_of_adelicSmooth hs f.property.1 f.property.2.1
  have hw := integrable_weight_smul_heightTwistedOperator S.measure hρ (S.orbit hm hz)
    (S.integrable_splitTest f.integrable) hr.1 (fun p => (𝐞 ⟪p, X⟫ : ℂ))
    (by fun_prop) (fun _ => Circle.norm_coe _) (U x)
  have he := integral_fourierChar_smul_heightTwistedOperator S.measure hρ (S.orbit hm hz)
    (S.integrable_splitTest f.integrable) hr.1 (S.continuousAt_fibre f X) (U x)
  simp only [inner_boundedTest, S.integrated_eq hm hz hρ f.integrable]
  trans inner ℂ (y : E) (integratedOperator S.measure hρ (S.orbit hm hz)
    (fun g => B.splitTest f.val (g, X)) (S.integrable_fibre f hs X) (U x))
  · simp [fibreTest, summandCompression]
  rw [← he, ← integral_inner hw]
  exact integral_congr_ae (Filter.Eventually.of_forall fun p => by
    simp only [inner_smul_right, real_inner_comm X p])

/-- Uniform control of the normalized frequency and height families. The
summable label weights and frequency majorant precede the bounded factor. -/
def UniformFibreEstimate : Prop :=
  ∃ (c : J → ℝ) (g : A → ℝ), Summable c ∧ (∀ j, 0 ≤ c j) ∧
    Integrable g ∧ (∀ p, 0 ≤ g p) ∧ ∀ U : E →L[ℂ] E,
      let T := boundedTest hρ hm U f B W
      let Z := S.fibreTest hρ hm U f hz hs W
      TraceNormEstimate T ∧ AbsoluteTraces (fun j p => operatorTrace (T j p)) ∧
      (∀ j p (s : Set (W j)) (b : HilbertBasis s ℂ (W j)),
        traceNormIn b (T j p) ≤ c j * (g p * ‖U‖)) ∧
      ∀ j X, IsTraceClass (Z j X) ∧
        (∀ (s : Set (W j)) (b : HilbertBasis s ℂ (W j)),
          traceNormIn b (Z j X) ≤ c j * ((∫ p, g p) * ‖U‖)) ∧
        (∫ p, (𝐞 ⟪X, p⟫ : ℂ) * operatorTrace (T j p)) = operatorTrace (Z j X)

variable {hs W} {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsCompact (K : Set (AdelicGroupPoints F G)))
  (hf : ∀ k ∈ K, ∀ g, f.val (k * g) = f.val g)
  (R : EllipticRows.{u,v,w,r} hs B ρ W K)

include hK hf R in
/-- The same spectral bound gives the trace estimate and inversion identity at
all heights. The spaces need not be separable. -/
theorem EllipticRows.uniformFibreEstimate : UniformFibreEstimate hρ hm f S hz hs W := by
  obtain ⟨Q, g, hi, hn, hQ⟩ := R.exists_boundedTest_bound hρ hm hK f hf S hz
  refine ⟨_, g, Q.labels, fun j => tsum_nonneg (Q.nonneg j), hi, hn, fun U => ?_⟩
  have h := hQ U
  refine ⟨h.estimate, h.absolute, h.pointwise, fun j X => ?_⟩
  have hp : Continuous (fun p => (𝐞 ⟪X, p⟫ : ℂ)) := by fun_prop
  have ht := h.weakIntegral j _ hp.aestronglyMeasurable (fun _ => Circle.norm_coe _)
    (S.fibreTest hρ hm U f hz hs W j X)
    (fun i => S.inner_fibreTest hρ hm U f hz hs W j X (Q.basis j i))
  simpa only [integral_mul_const] using ht

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
