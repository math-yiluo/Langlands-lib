import Langlands.TraceFormula.ArchimedeanTensorTraceDetection
import Langlands.TraceFormula.SplitInfiniteConvolutionMatching

/-! # A matched pair of smooth adelic archimedean convolutions -/

noncomputable section

open MeasureTheory NumberField
open Langlands.Global hiding InfinitePlace
open Langlands.Global.AdelicFunctoriality Langlands.Global.ArchimedeanGL
open Langlands.BaseChange Langlands.Hecke
open scoped CompactlySupported NumberField.LiesOver

namespace Langlands.TraceFormula

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

/-- A single convolution in one actual infinite completion, with all three
functions smooth and compactly supported. -/
structure SmoothInfiniteLocalConvolution {F : Type u} [Field F]
    (a : InfinitePlace F) (n : ℕ) (m : Measure (GeneralLinear n a.Completion)) where
  leftTest : C_c(GeneralLinear n a.Completion, ℂ)
  rightTest : C_c(GeneralLinear n a.Completion, ℂ)
  value : C_c(GeneralLinear n a.Completion, ℂ)
  left_smooth : IsSmoothInfiniteLocalTest a leftTest
  right_smooth : IsSmoothInfiniteLocalTest a rightTest
  value_smooth : IsSmoothInfiniteLocalTest a value
  convolution : convolutionIntegral m leftTest rightTest = value

section Product

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)
  (m : ∀ a : InfinitePlace F, Measure (GeneralLinear n a.Completion))
  (B : ∀ a, SmoothInfiniteLocalConvolution a n (m a))

/-- The left global factor of the product of local convolutions. -/
def archimedeanConvolutionLeft : SmoothCompactKernel F n :=
  archimedeanSmoothTensor (fun a => (B a).leftTest) fun a => (B a).left_smooth

/-- The right global factor of the product of local convolutions. -/
def archimedeanConvolutionRight : SmoothCompactKernel F n :=
  archimedeanSmoothTensor (fun a => (B a).rightTest) fun a => (B a).right_smooth

/-- The product of the local convolution values. -/
def archimedeanConvolutionValue : C_c(InfiniteAdelicGL F n, ℂ) :=
  archimedeanTensorTest F n fun a => (B a).value

theorem archimedeanConvolutionTensor [∀ a, (m a).IsHaarMeasure] :
    convolutionIntegral (infiniteAdelicProductHaar F n m)
      (archimedeanConvolutionLeft F n m B).val.val (archimedeanConvolutionRight F n m B).val.val =
      archimedeanConvolutionValue F n m B := by
  funext x
  change convolutionIntegral (infiniteAdelicProductHaar F n m)
    (archimedeanTensorTest F n fun a => (B a).leftTest)
    (archimedeanTensorTest F n fun a => (B a).rightTest) x = _
  rw [convolution_archimedeanTensorPair F n m]
  change (∏ a, convolutionIntegral (m a) (B a).leftTest (B a).rightTest
    (infiniteAdelicGLCoordinates F n x a)) =
    ∏ a, (B a).value (infiniteAdelicGLCoordinates F n x a)
  simp only [(B _).convolution]

end Product

section Matching

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ)
  (σ : L ≃ₐ[K] L) (l : ℕ)
  (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
  (mL : ∀ w : InfinitePlace L, Measure (GeneralLinear n w.Completion))

set_option hygiene false in
local notation "E∞" => fun a : InfinitePlace K => LocalBaseChangeAlgebra K L (.inl a)

private local instance (a : InfinitePlace K) : Field (placeCompletion K (.inl a)) :=
  inferInstanceAs (Field a.Completion)
private local instance (a : InfinitePlace K) : IsTopologicalDivisionRing (placeCompletion K (.inl a)) :=
  inferInstanceAs (IsTopologicalDivisionRing a.Completion)
private local instance (a : InfinitePlace K) : Algebra a.Completion (E∞ a) :=
  LocalBaseChangeAlgebra.algebra K L (.inl a)

/-- One concordant product of actual infinite-place convolutions. The upper
product Haar normalization and the local measures for concordance may be
chosen separately. -/
structure MatchedAdelicArchimedeanConvolution where
  mWeil : ∀ a : InfinitePlace K, Measure (GeneralLinear n (E∞ a))
  mWeil_haar : ∀ a, (mWeil a).IsHaarMeasure
  lower : ∀ a, SmoothInfiniteLocalConvolution a n (mF a)
  upper : ∀ w, SmoothInfiniteLocalConvolution w n (mL w)
  matching (a : InfinitePlace K) :
    AreConcordant (localGalois K L σ (.inl a)) l (mF a) (mWeil a)
      (fun x => ∏ q : InfinitePlacesAbove L a,
        (upper q.1).value (infiniteWeilMatrixCoordinates K L a n x q)) (lower a).value

/-- An upper family of smooth convolutions is retained exactly in a matched
pair of infinite adelic tensors. -/
def MatchedAdelicArchimedeanConvolutionStatement : Prop :=
  IsUnramifiedAtInfinitePlaces K L → 2 ≤ l → IsCyclicAlgebra σ l →
    (∀ a, (mF a).IsHaarMeasure) →
    ∀ upper : ∀ w, SmoothInfiniteLocalConvolution w n (mL w),
      ∃ M : MatchedAdelicArchimedeanConvolution K L n σ l mF mL, M.upper = upper

theorem matchedAdelicArchimedeanConvolution :
    MatchedAdelicArchimedeanConvolutionStatement K L n σ l mF mL := by
  intro hun hle hσ hmF upper
  let : IsUnramifiedAtInfinitePlaces K L := hun
  let : ∀ a, (mF a).IsHaarMeasure := hmF
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have he : l = k + 2 := hk.trans (Nat.add_comm _ _)
  rw [he] at hσ ⊢
  choose mWeil hWeil f f₁ f₂ hf hf₁ hf₂ hconv hmatch using fun a =>
    splitInfiniteConvolutionMatching K L a n k σ (mF a) hσ
      (fun q => (upper q.1).value) (fun q => (upper q.1).value_smooth)
  exact ⟨⟨mWeil, hWeil, fun a => ⟨f₁ a, f₂ a, f a, hf₁ a, hf₂ a, hf a, hconv a⟩,
    upper, hmatch⟩, rfl⟩

end Matching

end Langlands.TraceFormula
