import Langlands.TraceFormula.CyclicAdelicTestTensor
import Langlands.TraceFormula.CyclicAdelicOrbitalTensor
import Langlands.TraceFormula.CompactSmoothAdelicGLTestConvolution
import Langlands.TraceFormula.GeneralLinearTensorSimpleTraceFormulaReduction
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalTest

/-! # Convolutions of pulled-back adelic tensors on the cyclic Weil group -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NumberField CompactlySupported

namespace Langlands.TraceFormula

open Global Global.AdelicGroupPoints Global.AdelicFunctoriality
open Global.FunctionalEquationComparison GlobalizationTensor HarmonicAnalysis

universe u

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] (n : ℕ)

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L n
set_option hygiene false in
local notation "Φ" => cyclicWeilAdelicMap K L n

/-- The Borel σ-algebra on `GL_n(𝔸_L)`. -/
local instance cyclicAdelicGLMeasurableSpace : MeasurableSpace (AdelicGL L n) := borel _

local instance cyclicAdelicGLBorelSpace : BorelSpace (AdelicGL L n) := ⟨rfl⟩

local instance cyclicInfiniteGLMeasurableSpace : MeasurableSpace (InfiniteAdelicGL L n) :=
  ArchimedeanGL.borelMeasurableSpace L n

local instance cyclicInfiniteGLBorelSpace : BorelSpace (InfiniteAdelicGL L n) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace L n

/-- The archimedean convolution `x ↦ ∫ α(z) α'(z⁻¹ x)` for the slice over `K'` of the image
of `μW` under the adelic Weil comparison. -/
def cyclicArchimedeanConvolution (μW : Measure (AdelicGroupPoints K W))
    (K' : Set (FiniteAdelicGL L n)) (α α' : ArchimedeanGL.SmoothCompactKernel L n)
    (x : InfiniteAdelicGL L n) : ℂ :=
  ∫ z, α.val.val z * α'.val.val (z⁻¹ * x)
    ∂finiteSliceMeasure L n (μW.map (cyclicWeilAdelicEquiv K L n)) K'

/-- The convolution of two pulled-back tensors, the first with finite factor the indicator of
a compact open subgroup fixing the second finite factor on the left. -/
theorem convolution_cyclicAdelicTensor_subgroupIndicator (μW : Measure (AdelicGroupPoints K W))
    (K' : OpenSubgroup (FiniteAdelicGL L n)) (hK : IsCompact (K' : Set (FiniteAdelicGL L n)))
    (b : CompactFiniteGLTest L n) (hKb : ∀ k ∈ K', ∀ x, b.val (k * x) = b.val x)
    (α α' : ArchimedeanGL.SmoothCompactKernel L n) (g : AdelicGroupPoints K W) :
    ∫ y, cyclicAdelicTensor K L n α (CompactFiniteGLTest.subgroupIndicator L n K' hK) y *
        cyclicAdelicTensor K L n α' b (y⁻¹ * g) ∂μW =
      archimedeanFiniteTensor L n (cyclicArchimedeanConvolution K L n μW K' α α') b (Φ g) := by
  let E := cyclicWeilAdelicEquiv K L n
  have h1 := Hecke.convolutionIntegral_comp_continuousMulEquiv E μW
    (adelicTestTensor L n α (CompactFiniteGLTest.subgroupIndicator L n K' hK))
    (adelicTestTensor L n α' b) g
  rw [Hecke.convolutionIntegral, Hecke.convolutionIntegral] at h1
  have h2 := CompactSmoothAdelicGLTest.convolution_tensor_subgroupIndicator L n (μW.map E) K' hK
    b hKb α α' (E g)
  have hE : E g = Φ g := congrFun (cyclicWeilAdelicEquiv_coe K L n) g
  rw [hE] at h2
  rw [hE] at h1
  exact h1.trans h2

/-- The convolution of two compactly supported continuous functions on the adelic Weil group,
as a compactly supported continuous function. -/
def cyclicConvolutionTest (μW : Measure (AdelicGroupPoints K W)) [IsFiniteMeasureOnCompacts μW]
    (f₁ f₂ : C_c(AdelicGroupPoints K W, ℂ)) : C_c(AdelicGroupPoints K W, ℂ) :=
  ⟨⟨fun g => ∫ y, f₁ y * f₂ (y⁻¹ * g) ∂μW,
    Langlands.Analysis.continuous_convolution_compactlySupported μW f₁ f₂⟩,
    Langlands.Analysis.hasCompactSupport_convolution_compactlySupported μW f₁ f₂⟩

omit [NumberField L] in
theorem cyclicConvolutionTest_apply (μW : Measure (AdelicGroupPoints K W))
    [IsFiniteMeasureOnCompacts μW] (f₁ f₂ : C_c(AdelicGroupPoints K W, ℂ))
    (g : AdelicGroupPoints K W) :
    cyclicConvolutionTest K L n μW f₁ f₂ g = ∫ y, f₁ y * f₂ (y⁻¹ * g) ∂μW :=
  rfl

section Positivity

/-- The real part of the integral of a function with nonnegative real values is the integral of
its real part. -/
theorem integral_re_of_isNonnegReal {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℂ)
    (hF : ∀ z, IsNonnegReal (F z)) : (∫ z, F z ∂ν).re = ∫ z, (F z).re ∂ν := by
  have h : (fun z => F z) = fun z => ((F z).re : ℂ) :=
    funext fun z => Complex.ext (by simp) (by simp [(hF z).2])
  rw [h, integral_complex_ofReal, Complex.ofReal_re]

/-- The archimedean convolution of two kernels with nonnegative real values has nonnegative real
part. -/
theorem cyclicArchimedeanConvolution_re_nonneg (μW : Measure (AdelicGroupPoints K W))
    (K' : Set (FiniteAdelicGL L n)) (α α' : ArchimedeanGL.SmoothCompactKernel L n)
    (hα : ∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap L n α g))
    (hα' : ∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap L n α' g))
    (x : InfiniteAdelicGL L n) :
    0 ≤ (cyclicArchimedeanConvolution K L n μW K' α α' x).re := by
  have hF : ∀ z, IsNonnegReal (α.val.val z * α'.val.val (z⁻¹ * x)) :=
    fun z => (hα z).mul (hα' (z⁻¹ * x))
  rw [cyclicArchimedeanConvolution, integral_re_of_isNonnegReal _ _ hF]
  exact integral_nonneg fun z => (hF z).1

/-- For a Haar measure `μW`, a compact open subgroup `K'`, and kernels with nonnegative real
values, the first positive at the identity and the second at `x₀`, the archimedean convolution
has positive real part at `x₀`. -/
theorem cyclicArchimedeanConvolution_re_pos (μW : Measure (AdelicGroupPoints K W))
    [μW.IsHaarMeasure] (K' : OpenSubgroup (FiniteAdelicGL L n))
    (hK : IsCompact (K' : Set (FiniteAdelicGL L n)))
    (α α' : ArchimedeanGL.SmoothCompactKernel L n)
    (hα : ∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap L n α g))
    (hα' : ∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap L n α' g))
    (x₀ : InfiniteAdelicGL L n) (h₁ : 0 < (ArchimedeanGL.kernelToContinuousMap L n α 1).re)
    (h₂ : 0 < (ArchimedeanGL.kernelToContinuousMap L n α' x₀).re) :
    0 < (cyclicArchimedeanConvolution K L n μW K' α α' x₀).re := by
  have hF : ∀ z, IsNonnegReal (α.val.val z * α'.val.val (z⁻¹ * x₀)) :=
    fun z => (hα z).mul (hα' (z⁻¹ * x₀))
  rw [cyclicArchimedeanConvolution, integral_re_of_isNonnegReal _ _ hF]
  have := isHaarMeasure_finiteSliceMeasure L n
    (μW.map (cyclicWeilAdelicEquiv K L n)) K' hK
  have hc₁ : Continuous fun z => α.val.val z :=
    (ArchimedeanGL.kernelToContinuousMap L n α).continuous
  have hc₂ : Continuous fun z => α'.val.val z :=
    (ArchimedeanGL.kernelToContinuousMap L n α').continuous
  have hcont : Continuous fun z : InfiniteAdelicGL L n => (α.val.val z * α'.val.val (z⁻¹ * x₀)).re :=
    Complex.continuous_re.comp (hc₁.mul (hc₂.comp (continuous_inv.mul continuous_const)))
  have hsupp : HasCompactSupport fun z : InfiniteAdelicGL L n =>
      (α.val.val z * α'.val.val (z⁻¹ * x₀)).re := by
    have h : HasCompactSupport fun z : InfiniteAdelicGL L n =>
        α.val.val z * α'.val.val (z⁻¹ * x₀) :=
      HasCompactSupport.mul_right (f := fun z => α.val.val z) α.property
    exact h.comp_left (g := Complex.re) Complex.zero_re
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) hsupp
    (fun z => (hF z).1) ?_
  have h1 : (α.val.val 1 * α'.val.val (1⁻¹ * x₀)).re > 0 := by
    rw [inv_one, one_mul]
    exact IsNonnegReal.mul_pos (hα 1) (hα' x₀) h₁ h₂
  exact h1.ne'

open scoped Pointwise in
/-- The archimedean convolution vanishes outside the product of the supports of the two
kernels. -/
theorem cyclicArchimedeanConvolution_mem_of_ne_zero (μW : Measure (AdelicGroupPoints K W))
    (K' : Set (FiniteAdelicGL L n)) (α α' : ArchimedeanGL.SmoothCompactKernel L n)
    (x : InfiniteAdelicGL L n) (hx : cyclicArchimedeanConvolution K L n μW K' α α' x ≠ 0) :
    x ∈ tsupport (fun z => α.val.val z) * tsupport (fun z => α'.val.val z) := by
  by_contra h
  apply hx
  unfold cyclicArchimedeanConvolution
  have h0 : (fun z => α.val.val z * α'.val.val (z⁻¹ * x)) = fun _ => 0 := by
    funext z
    by_contra hz
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hz
    exact h ⟨z, subset_tsupport _ h1, z⁻¹ * x, subset_tsupport _ h2, mul_inv_cancel_left z x⟩
  rw [h0, integral_zero]

end Positivity

section Orbital

open Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.QuotientIntegration
open AdelicGroupAutomorphism

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

local instance : DecidableEq (FinitePlace L) := Classical.decEq _

variable (P : Finset (FinitePlace K)) (S : Finset (FinitePlace L))

set_option hygiene false in
local notation "H" => normOneSubgroup K W

variable (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ W)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
  (hc : IsCentral i) (a : Aut W)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
/-- **Convolution form of the three-factor nonvanishing.** Under the hypotheses of
`cyclicTensor_twistedOrbital_ne_zero` without the archimedean factor, for kernels `α`, `α'`
with nonnegative real values, positive at `1` and at the archimedean component of `δ`, there is
a compact open subgroup `K'` of `GL_n(𝔸_{L,f})` such that the convolution, for the
Haar measure of the Weil group, of the pullbacks of `α ⊗ 1_{K'}` and `α' ⊗ b_F` is the pullback
of `c ⊗ b_F` for the archimedean convolution `c`, and its positive average has nonzero twisted
orbital integral at `δ` for every compatible quotient measure. Here `b_F` is the finite test with
the factors `F` over the three lower places and `b` elsewhere. -/
theorem exists_cyclicConvolution_twistedOrbital_ne_zero
    (hL : GeneralLinearWeilAdelicLocalizationStatement.{u})
    [(Measure.haar : Measure H).IsMulRightInvariant] (ha : i ≫ a.asIso.hom = i)
    (p₀ p₁ p₂ : FinitePlace K) (h₀₁ : p₀ ≠ p₁) (h₀₂ : p₀ ≠ p₂) (h₁₂ : p₁ ≠ p₂)
    (hP : P = {p₀, p₁, p₂}) (hS : finitePlacesOver P ⊆ S)
    [MeasurableSpace (PlaceGroupPoints K W (.inr p₀))]
    [BorelSpace (PlaceGroupPoints K W (.inr p₀))]
    [MeasurableSpace (PlaceGroupPoints K W (.inr p₁))]
    [BorelSpace (PlaceGroupPoints K W (.inr p₁))]
    (δ : H) (hO : IsClosed (TwistedOrbit (normOneAut K a) δ))
    (hcomm : ∀ x y : twistedCentralizer (normOneAut K a).toMonoidHom δ, x * y = y * x)
    (hδS : ∀ w ∉ S, finiteComponent L n w (Φ δ) ∈ FiniteAdelicGL.localIntegral L n w)
    (b : ∀ w : FinitePlace L, SchwartzBruhat (FiniteLocalGL L n w))
    (hb : ∀ w x, b w x = 0 ∨ b w x = 1) (hbδ : ∀ w, b w (finiteComponent L n w (Φ δ)) = 1)
    (F : ∀ p : FinitePlace K, ∀ w : FinitePlacesAbove L p, SchwartzBruhat (FiniteLocalGL L n w.val))
    (hF₂ : ∀ w x, F p₂ w x = 0 ∨ F p₂ w x = 1)
    (hF₂δ : ∀ w, F p₂ w (finiteComponent L n w.val (Φ δ)) = 1)
    (ht₀ : LocalTwistedOrbitalNonvanishingAt K W p₀ a
      (normOneFinitePlaceProjection K W p₀ δ) (cyclicLowerTestFactor K L n p₀ (F p₀)))
    (ht₁ : LocalTwistedOrbitalNonvanishingAt K W p₁ a
      (normOneFinitePlaceProjection K W p₁ δ) (cyclicLowerTestFactor K L n p₁ (F p₁)))
    (α α' : ArchimedeanGL.SmoothCompactKernel L n)
    (hαnn : ∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap L n α g))
    (hαpos : 0 < (ArchimedeanGL.kernelToContinuousMap L n α 1).re)
    (hα'nn : ∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap L n α' g))
    (hα'pos : 0 < (ArchimedeanGL.kernelToContinuousMap L n α'
      (AdelicGL.infinite L n (Φ δ))).re) :
    ∃ (K' : OpenSubgroup (FiniteAdelicGL L n))
      (hK : IsCompact (K' : Set (FiniteAdelicGL L n))),
      (∀ g, cyclicConvolutionTest K L n Measure.haar
          (cyclicAdelicTensor K L n α (CompactFiniteGLTest.subgroupIndicator L n K' hK))
          (cyclicAdelicTensor K L n α'
            (finiteTest L n S (extendUpperTests K L n P (fun p => F p.val) b))) g =
        archimedeanFiniteTensor L n (cyclicArchimedeanConvolution K L n Measure.haar K' α α')
          (finiteTest L n S (extendUpperTests K L n P (fun p => F p.val) b)) (Φ g)) ∧
      ∀ (μC : Measure (twistedCentralizer (normOneAut K a).toMonoidHom δ))
        [μC.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
        (ν : Measure (LeftQuotient (twistedCentralizer (normOneAut K a).toMonoidHom δ))),
        IsCompatible _ (Measure.haar : Measure H) μC ν →
        twistedOrbitalIntegral (normOneAut K a).toMonoidHom δ ν
          (normOnePositiveAverage K W T i (normalizedPositiveHaarMeasure K W T i hi I e hc)
            (cyclicConvolutionTest K L n Measure.haar
              (cyclicAdelicTensor K L n α (CompactFiniteGLTest.subgroupIndicator L n K' hK))
              (cyclicAdelicTensor K L n α'
                (finiteTest L n S (extendUpperTests K L n P (fun p => F p.val) b))))) ≠ 0 := by
  let bF := finiteTest L n S (extendUpperTests K L n P (fun p => F p.val) b)
  let bF₀ := finiteTest L n S (extendUpperTests K L n P
    (fun p => cyclicBaselineFamily K L n p₂ F b p.val) b)
  obtain ⟨K₁, hK₁, hinv₁⟩ := CompactFiniteGLTest.exists_compactOpen_leftInvariant L n bF
  obtain ⟨K₂, -, hinv₂⟩ := CompactFiniteGLTest.exists_compactOpen_leftInvariant L n bF₀
  let K' := K₁ ⊓ K₂
  have hsub : (K' : Set (FiniteAdelicGL L n)) ⊆ K₁ := fun x hx => (OpenSubgroup.mem_inf.mp hx).1
  have hK' : IsCompact (K' : Set (FiniteAdelicGL L n)) :=
    hK₁.of_isClosed_subset K'.isClosed hsub
  let μG : Measure (AdelicGroupPoints K W) := Measure.haar
  let c := cyclicArchimedeanConvolution K L n μG K' α α'
  have hf : ∀ g, cyclicConvolutionTest K L n μG
      (cyclicAdelicTensor K L n α (CompactFiniteGLTest.subgroupIndicator L n K' hK'))
      (cyclicAdelicTensor K L n α' bF) g = archimedeanFiniteTensor L n c bF (Φ g) := fun g =>
    (cyclicConvolutionTest_apply K L n μG _ _ g).trans
      (convolution_cyclicAdelicTensor_subgroupIndicator K L n μG K' hK' bF
        (fun k hk => hinv₁ k (OpenSubgroup.mem_inf.mp hk).1) α α' g)
  have hf₀ : ∀ g, cyclicConvolutionTest K L n μG
      (cyclicAdelicTensor K L n α (CompactFiniteGLTest.subgroupIndicator L n K' hK'))
      (cyclicAdelicTensor K L n α' bF₀) g = archimedeanFiniteTensor L n c bF₀ (Φ g) := fun g =>
    (cyclicConvolutionTest_apply K L n μG _ _ g).trans
      (convolution_cyclicAdelicTensor_subgroupIndicator K L n μG K' hK' bF₀
        (fun k hk => hinv₂ k (OpenSubgroup.mem_inf.mp hk).2) α α' g)
  refine ⟨K', hK', hf, ?_⟩
  intro μC _ _ _ ν hν
  exact cyclicTensor_twistedOrbital_ne_zero K L n P S T i hi I e hc a hL ha p₀ p₁ p₂
    h₀₁ h₀₂ h₁₂ hP hS δ hO hcomm hδS c
    (cyclicArchimedeanConvolution_re_nonneg K L n μG K' α α' hαnn hα'nn)
    (cyclicArchimedeanConvolution_re_pos K L n μG K' hK' α α' hαnn hα'nn _ hαpos hα'pos)
    b hb hbδ F hF₂ hF₂δ ht₀ ht₁ _ _ hf hf₀ μC ν hν

end Orbital

end Langlands.TraceFormula
