import Langlands.TraceFormula.MatchedAdelicArchimedeanSmoothing
import Langlands.TraceFormula.AdelicTensorConvolutionNormalization
import Langlands.TraceFormula.WeilGeneralLinearCuspidalTransport

/-! # Adelic convolutions with matched archimedean and prescribed finite factors -/

noncomputable section

universe u v

open MeasureTheory AlgebraicGeometry CategoryTheory
open Langlands.Global hiding InfinitePlace
open Langlands.Global.AdelicFunctoriality Langlands.Global.ArchimedeanGL
open Langlands.Global.AdelicWeilRestriction Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Hecke
open scoped CompactlySupported CategoryTheory.MonObj

namespace Langlands.TraceFormula

open GlobalizationTensor

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 300000

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

section Tensor

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)
  (s : Finset (FinitePlace F))

/-- The finite tensor of the given local Schwartz–Bruhat tests and the integral tail. -/
def compactFiniteGlobalizationTest (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL F n v)) :
    CompactFiniteGLTest F n :=
  let b := finiteSchwartzTest F n s f
  ⟨⟨b, b.locallyConstant⟩, b.hasCompactSupport⟩

/-- Pullback of one smooth compact adelic tensor by a homeomorphism as a compact test. -/
def pullbackCompactAdelicTensor {B : Type v} [TopologicalSpace B] (e : B ≃ₜ AdelicGL F n)
    (a : SmoothCompactKernel F n) (b : CompactFiniteGLTest F n) : C_c(B, ℂ) :=
  let h := CompactSmoothAdelicGLTest.tensor F n a b
  ⟨⟨h.val ∘ e, (CompactSmoothAdelicGLTest.continuous F n h).comp e.continuous⟩,
    (CompactSmoothAdelicGLTest.hasCompactSupport F n h).comp_homeomorph e⟩

@[simp] theorem pullbackCompactAdelicTensor_apply {B : Type v} [TopologicalSpace B]
    (e : B ≃ₜ AdelicGL F n) (a : SmoothCompactKernel F n) (b : CompactFiniteGLTest F n) (x : B) :
    pullbackCompactAdelicTensor F n e a b x = adelicTestTensor F n a b (e x) := rfl

/-- The smooth tensor with this finite factor has exactly the globalization test values. -/
theorem adelicTestTensor_eq_globalizationTest (b : C_c(InfiniteAdelicGL F n, ℂ))
    (a : SmoothCompactKernel F n) (ha : ∀ z, a.val.val z = b z)
    (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL F n v)) :
    adelicTestTensor F n a (compactFiniteGlobalizationTest F n s f) = test F n s b f := by
  funext x
  rw [test_apply, mul_assoc]
  change a.val.val (AdelicGL.infinite F n x) *
    finiteSchwartzTest F n s f (AdelicGL.finite F n x) = _
  rw [ha, finiteSchwartzTest_apply]
  rfl

/-- Globalize a single archimedean convolution while retaining the given finite
tensor in the right convolution factor. The equality holds after transport to
any topologically isomorphic adelic group and for any Haar measure there. -/
theorem exists_globalizationTensorConvolution {B : Type v} [Group B] [TopologicalSpace B]
    [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
    (e : B ≃ₜ* AdelicGL F n) (mAd : Measure B) [mAd.IsHaarMeasure]
    (ν : Measure (InfiniteAdelicGL F n)) [ν.IsHaarMeasure]
    (a a' : SmoothCompactKernel F n) (b : C_c(InfiniteAdelicGL F n, ℂ))
    (hb : convolutionIntegral ν a.val.val a'.val.val = (b : InfiniteAdelicGL F n → ℂ))
    (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL F n v)) :
    ∃ (a₁ : SmoothCompactKernel F n) (b₁ : CompactFiniteGLTest F n),
      convolutionIntegral mAd (pullbackCompactAdelicTensor F n e.toHomeomorph a₁ b₁)
        (pullbackCompactAdelicTensor F n e.toHomeomorph a' (compactFiniteGlobalizationTest F n s f)) =
        (test F n s b f : AdelicGL F n → ℂ) ∘ e := by
  let μ₀ := mAd.map e
  let : μ₀.IsHaarMeasure := e.isHaarMeasure_map mAd
  let b' := compactFiniteGlobalizationTest F n s f
  obtain ⟨U, hU, c, _, hconv⟩ := adelicTensorConvolutionNormalization F n μ₀ ν a a' b'
  refine ⟨(c : ℂ) • a, CompactFiniteGLTest.subgroupIndicator F n U hU, ?_⟩
  funext x
  change convolutionIntegral mAd
    (adelicTestTensor F n ((c : ℂ) • a) (CompactFiniteGLTest.subgroupIndicator F n U hU) ∘ e)
    (adelicTestTensor F n a' b' ∘ e) x = _
  rw [convolutionIntegral_comp_continuousMulEquiv e]
  change convolutionIntegral μ₀ _ _ (e x) = _
  rw [hconv, hb, Function.comp_apply, test_apply, mul_assoc]
  change b (AdelicGL.infinite F n (e x)) * finiteSchwartzTest F n s f (AdelicGL.finite F n (e x)) = _
  rw [finiteSchwartzTest_apply]
  rfl

end Tensor

section BaseChange

private local instance smoothingGlobalizationAffine (F : Type u) [Field F] (n : ℕ) :
    IsAffine (cyclicBaseGroup F n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)
private local instance smoothingGlobalizationSmooth (F : Type u) [Field F] (n : ℕ) :
    Smooth (cyclicBaseGroup F n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (r : ℕ) (s : Finset (FinitePlace K))

local notation "n" => (r + 1)
local notation "G" => cyclicBaseGroup K n
local notation "W" => cyclicWeilGroup K L n
local notation "S" => numberFieldLevelPlaces K s
local notation "SU" => numberFieldExceptionalPreimage (L := L) s
local notation "eF" => GeneralLinearGroupPoints.adelicHomeomorph K n

/-- The topological comparison for the earlier point map used in adelic factorization,
expressed through the same Weil isomorphism as cuspidal transport. -/
def cyclicWeilAdelicHomeomorph : AdelicGroupPoints K W ≃ₜ* AdelicGL L n :=
  (ambientEquiv K L (WeilGeneralLinearCuspidalTransport.weilIso K L r)).trans
    (GeneralLinearGroupPoints.adelicHomeomorph L n)

@[simp] theorem cyclicWeilAdelicHomeomorph_apply (x : AdelicGroupPoints K W) :
    cyclicWeilAdelicHomeomorph K L r x = cyclicWeilAdelicMap K L n x :=
  (WeilGeneralLinearCuspidalTransport.matrixPoint_eq K L r x).symm

local notation "eE" => cyclicWeilAdelicHomeomorph K L r

/-- Realize the adelic tensors at a successor smoothing exponent as convolutions of
smooth compact tensors, with the same finite factors at the fixed common base level. -/
def BaseChangeSmoothingGlobalizationStatement {σ : L ≃ₐ[K] L} {m : ℕ}
  {μF : ∀ a : NumberField.InfinitePlace K, Measure (GeneralLinear n a.Completion)}
  (T : MatchedAdelicArchimedeanSmoothing K L n σ m μF)
  (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v))
  (φ : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w)) : Prop := by
  exact ∀ (μG : Measure (AdelicGroupPoints K G)) [μG.IsHaarMeasure]
    (μW : Measure (AdelicGroupPoints K W)) [μW.IsHaarMeasure] (k : ℕ),
    ∃ (aF : SmoothCompactKernel K n) (bF : CompactFiniteGLTest K n)
      (aE : SmoothCompactKernel L n) (bE : CompactFiniteGLTest L n),
      let f₁ : C_c(AdelicGroupPoints K G, ℂ) := pullbackCompactAdelicTensor K n (eF).toHomeomorph aF bF
      let φ₁ : C_c(AdelicGroupPoints K W, ℂ) := pullbackCompactAdelicTensor L n (eE).toHomeomorph aE bE
      let f₂ : C_c(AdelicGroupPoints K G, ℂ) := pullbackCompactAdelicTensor K n (eF).toHomeomorph
        (archimedeanSmoothTensor (T.lower k) (T.lower_smooth k)) (compactFiniteGlobalizationTest K n s f)
      let φ₂ : C_c(AdelicGroupPoints K W, ℂ) := pullbackCompactAdelicTensor L n (eE).toHomeomorph
        (archimedeanSmoothTensor (T.upper k) (T.upper_smooth k)) (compactFiniteGlobalizationTest L n SU φ)
      IsAdelicFactorization K S (baseTensorLocalFactors K n s (T.lower k) f) (glIntegralFamily K n) f₂ ∧
      IsAdelicFactorization K S (weilTensorLocalFactors K L n s (T.upper k) φ) (localIntegralFamily K L n) φ₂ ∧
      IsAdelicFactorization K S (baseTensorLocalFactors K n s (T.lower (k + 1)) f)
        (glIntegralFamily K n) (convolutionIntegral μG f₁ f₂) ∧
      IsAdelicFactorization K S (weilTensorLocalFactors K L n s (T.upper (k + 1)) φ)
        (localIntegralFamily K L n) (convolutionIntegral μW φ₁ φ₂)

theorem baseChangeSmoothingGlobalization {σ : L ≃ₐ[K] L} {m : ℕ}
  {μF : ∀ a : NumberField.InfinitePlace K, Measure (GeneralLinear n a.Completion)}
  (T : MatchedAdelicArchimedeanSmoothing K L n σ m μF)
  (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL K n v))
  (φ : ∀ w : SU, SchwartzBruhat (FiniteLocalGL L n w)) :
    BaseChangeSmoothingGlobalizationStatement K L r s T f φ := by
  intro μG _ μW _ k
  let : T.νF.IsHaarMeasure := T.νF_isHaar
  let : T.νE.IsHaarMeasure := T.νE_isHaar
  let a (j : ℕ) := archimedeanSmoothTensor (T.lower j) (T.lower_smooth j)
  let α (j : ℕ) := archimedeanSmoothTensor (T.upper j) (T.upper_smooth j)
  let fAt (j : ℕ) := test K n s (archimedeanTensorTest K n (T.lower j)) f
  let φAt (j : ℕ) := test L n SU (archimedeanTensorTest L n (T.upper j)) φ
  have ha : convolutionIntegral T.νF (a 0).val.val (a k).val.val =
      archimedeanTensorTest K n (T.lower (k + 1)) := T.lower_conv k
  have hα : convolutionIntegral T.νE (α 0).val.val (α k).val.val =
      archimedeanTensorTest L n (T.upper (k + 1)) := T.upper_conv k
  obtain ⟨aF, bF, hF⟩ := exists_globalizationTensorConvolution K n s eF μG T.νF
    (a 0) (a k) _ ha f
  obtain ⟨aE, bE, hE⟩ := exists_globalizationTensorConvolution L n SU eE μW T.νE
    (α 0) (α k) _ hα φ
  have hrF : (pullbackCompactAdelicTensor K n (eF).toHomeomorph (a k)
        (compactFiniteGlobalizationTest K n s f) : AdelicGroupPoints K G → ℂ) =
      (fAt k : AdelicGL K n → ℂ) ∘ eF := by
    funext x
    rw [pullbackCompactAdelicTensor_apply, adelicTestTensor_eq_globalizationTest K n s _ _ (fun _ => rfl) f]
    rfl
  have hrE : (pullbackCompactAdelicTensor L n (eE).toHomeomorph (α k)
        (compactFiniteGlobalizationTest L n SU φ) : AdelicGroupPoints K W → ℂ) =
      (φAt k : AdelicGL L n → ℂ) ∘ eE := by
    funext x
    rw [pullbackCompactAdelicTensor_apply, adelicTestTensor_eq_globalizationTest L n SU _ _ (fun _ => rfl) φ]
    rfl
  have hBase (j : ℕ) := baseTensor_isAdelicFactorization K n s (T.lower j) f
  have hWeil (j : ℕ) : IsAdelicFactorization K S
      (weilTensorLocalFactors K L n s (T.upper j) φ) (localIntegralFamily K L n)
      ((φAt j : AdelicGL L n → ℂ) ∘ eE) := by
    have he : ((φAt j : AdelicGL L n → ℂ) ∘ eE) =
        fun x => φAt j (cyclicWeilAdelicMap K L n x) :=
      funext fun x => congrArg (φAt j) (cyclicWeilAdelicHomeomorph_apply K L r x)
    rw [he]
    exact weilTensor_isAdelicFactorization K L n s (T.upper j) φ
  refine ⟨aF, bF, aE, bE, ?_, ?_, ?_, ?_⟩
  · change IsAdelicFactorization K S _ _ (pullbackCompactAdelicTensor K n (eF).toHomeomorph (a k) _)
    rw [hrF]
    exact hBase k
  · change IsAdelicFactorization K S _ _ (pullbackCompactAdelicTensor L n (eE).toHomeomorph (α k) _)
    rw [hrE]
    exact hWeil k
  · change IsAdelicFactorization K S _ _ (convolutionIntegral μG _ (pullbackCompactAdelicTensor K n
      (eF).toHomeomorph (a k) _))
    rw [hF]
    exact hBase (k + 1)
  · change IsAdelicFactorization K S _ _ (convolutionIntegral μW _ (pullbackCompactAdelicTensor L n
      (eE).toHomeomorph (α k) _))
    rw [hE]
    exact hWeil (k + 1)

end BaseChange

end Langlands.TraceFormula
