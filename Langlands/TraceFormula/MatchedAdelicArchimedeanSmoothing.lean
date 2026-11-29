import Langlands.TraceFormula.SplitArchimedeanSmoothingTests
import Langlands.TraceFormula.ArchimedeanCompactPolynomialRankStatement

/-! # Matched archimedean smoothing on the two infinite adelic groups -/

noncomputable section

universe u v

open MeasureTheory NumberField
open Langlands.Global hiding InfinitePlace
open Langlands.Global.AdelicFunctoriality Langlands.Global.ArchimedeanGL
open Langlands.BaseChange Langlands.Hecke
open scoped CompactlySupported NumberField.LiesOver

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

section Product

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

local notation "G∞" => InfiniteAdelicGL F n

private local instance archimedeanProductFactor_locallyCompact (v : InfinitePlace F) :
    LocallyCompactSpace (GeneralLinear n v.Completion) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) v.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → v.Completion))
  infer_instance

private local instance archimedeanProductFactor_secondCountable (v : InfinitePlace F) :
    SecondCountableTopology (GeneralLinear n v.Completion) := by
  let : SecondCountableTopology v.Completion := infiniteCompletion_secondCountableTopology F v
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) v.Completion) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → v.Completion))
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) v.Completion)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

/-- Product Haar measure on the infinite adelic matrix group in its actual
completion coordinates. -/
def infiniteAdelicProductHaar (μ : ∀ v : InfinitePlace F, Measure (GeneralLinear n v.Completion)) : Measure G∞ :=
  (Measure.pi μ).map (infiniteAdelicGLCoordinates F n).symm

/-- The product of local Haar measures is Haar on the infinite adelic group. -/
theorem isHaarMeasure_infiniteAdelicProductHaar (μ : ∀ v : InfinitePlace F, Measure (GeneralLinear n v.Completion))
    [∀ v, (μ v).IsHaarMeasure] : (infiniteAdelicProductHaar F n μ).IsHaarMeasure := by
  exact (infiniteAdelicGLCoordinates F n).symm.isHaarMeasure_map (Measure.pi μ)

/-- With these product normalizations, one convolution with the initial tensor
increases the exponent of each factor's positive convolution power by one. -/
theorem convolution_archimedeanTensorTest (μ : ∀ v : InfinitePlace F, Measure (GeneralLinear n v.Completion))
    [∀ v, (μ v).IsHaarMeasure] (f : ∀ v, C_c(GeneralLinear n v.Completion, ℂ)) (k : ℕ) :
    convolutionIntegral (infiniteAdelicProductHaar F n μ) (archimedeanTensorTest F n f)
      (archimedeanTensorTest F n fun v => infiniteCompactConvolutionPower v n (μ v) (f v) k) =
    (archimedeanTensorTest F n fun v => infiniteCompactConvolutionPower v n (μ v) (f v) (k + 1)) := by
  let e := infiniteAdelicGLCoordinates F n
  let ν := infiniteAdelicProductHaar F n μ
  let : SecondCountableTopology G∞ := ArchimedeanUnitary.infiniteGL_secondCountableTopology F n
  let : ν.IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar F n μ
  have hν : ν.map e = Measure.pi μ := MeasurableEquiv.map_map_symm e.toHomeomorph.toMeasurableEquiv
  have hPower := finiteProductSmoothingPowers μ ν e (fun v => f v) hν
    (fun v => (f v).continuous) (fun v => (f v).hasCompactSupport)
  let test : C_c(G∞, ℂ) := archimedeanTensorTest F n f
  have h (j : ℕ) : positiveConvolutionPower ν test j =
      archimedeanTensorTest F n (fun v => infiniteCompactConvolutionPower v n (μ v) (f v) j) :=
    hPower j
  rw [← h k, ← h (k + 1)]
  exact (positiveConvolutionPower_succ ν (f := (test : G∞ → ℂ)) test.continuous
    test.hasCompactSupport k).symm

end Product

section Matching

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ)

set_option hygiene false in
local notation "K∞" => InfiniteAdelicGL K n
set_option hygiene false in
local notation "L∞" => InfiniteAdelicGL L n
set_option hygiene false in
local notation "E∞" => fun a : InfinitePlace K => LocalBaseChangeAlgebra K L (.inl a)

local instance matchedArchimedeanBaseField (a : InfinitePlace K) :
    Field (placeCompletion K (.inl a)) := inferInstanceAs (Field a.Completion)
local instance matchedArchimedeanBaseDivisionRing (a : InfinitePlace K) :
    IsTopologicalDivisionRing (placeCompletion K (.inl a)) :=
  inferInstanceAs (IsTopologicalDivisionRing a.Completion)
local instance matchedArchimedeanAlgebra (a : InfinitePlace K) : Algebra a.Completion (E∞ a) :=
  LocalBaseChangeAlgebra.algebra K L (.inl a)

private def fromAbove {D : InfinitePlace L → Type v}
    (x : ∀ (a : InfinitePlace K) (q : InfinitePlacesAbove L a), D q.1)
    (w : InfinitePlace L) : D w :=
  x (w.comap (algebraMap K L)) ⟨w, ⟨rfl⟩⟩

omit [NumberField K] [FiniteDimensional K L] in
private theorem fromAbove_apply {D : InfinitePlace L → Type v}
    (x : ∀ (a : InfinitePlace K) (q : InfinitePlacesAbove L a), D q.1)
    (a : InfinitePlace K) (q : InfinitePlacesAbove L a) : fromAbove K L x q.1 = x a q := by
  rcases q with ⟨w, hw⟩
  let := hw
  have h := InfinitePlace.LiesOver.comap_eq w a
  subst a
  rfl

/-- Simultaneously matched archimedean tensor tests for all smoothing exponents,
with a single archimedean convolution realizing each successor on both sides.
The two adelic measures are the product measures of the local factor measures,
and the measure on each completed Weil group is the product of the upper factor
measures in the Weil matrix coordinates. -/
structure MatchedAdelicArchimedeanSmoothing
    (σ : L ≃ₐ[K] L) (m : ℕ) (μF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
    where
  μE : ∀ a : InfinitePlace K, Measure (GeneralLinear n (E∞ a))
  μE_isHaar : ∀ a, (μE a).IsHaarMeasure
  μL : ∀ w : InfinitePlace L, Measure (GeneralLinear n w.Completion)
  μL_isHaar : ∀ w, (μL w).IsHaarMeasure
  μE_map : ∀ a, (μE a).map (infiniteWeilMatrixCoordinates K L a n) =
    Measure.pi (fun q : InfinitePlacesAbove L a => μL q.1)
  νF : Measure K∞
  νE : Measure L∞
  νF_eq : νF = infiniteAdelicProductHaar K n μF
  νE_eq : νE = infiniteAdelicProductHaar L n μL
  νF_isHaar : νF.IsHaarMeasure
  νE_isHaar : νE.IsHaarMeasure
  lower : ℕ → ∀ a : InfinitePlace K, C_c(GeneralLinear n a.Completion, ℂ)
  upper : ℕ → ∀ w : InfinitePlace L, C_c(GeneralLinear n w.Completion, ℂ)
  lower_smooth : ∀ k a, IsSmoothInfiniteLocalTest a (lower k a)
  upper_smooth : ∀ k w, IsSmoothInfiniteLocalTest w (upper k w)
  lower_conv : ∀ k, convolutionIntegral νF (archimedeanTensorTest K n (lower 0))
    (archimedeanTensorTest K n (lower k)) = (archimedeanTensorTest K n (lower (k + 1)))
  upper_conv : ∀ k, convolutionIntegral νE (archimedeanTensorTest L n (upper 0))
    (archimedeanTensorTest L n (upper k)) = (archimedeanTensorTest L n (upper (k + 1)))
  matching : ∀ k (a : InfinitePlace K),
    AreConcordant (localGalois K L σ (.inl a)) (m + 1) (μF a) (μE a)
      (fun x => ∏ q : InfinitePlacesAbove L a,
        upper k q.1 (infiniteWeilMatrixCoordinates K L a n x q)) (lower k a)

/-- In a cyclic extension unramified at infinity, any smooth compact family of seed
tests `f` on the base completions gives a matched adelic archimedean family built
from those seeds. The lower factor at exponent zero is the ordered convolution
power of the seed with `m + 1` factors, the upper factor at exponent zero at a
place above `a` is the seed at `a` pulled back to that completion, and the factors
at exponent `k` are the positive convolution powers of the factors at exponent
zero for the local factor measures. -/
def MatchedAdelicArchimedeanSmoothingStatement (σ : L ≃ₐ[K] L) (m : ℕ)
    (μF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
    [∀ a, (μF a).IsHaarMeasure] : Prop :=
  ∀ [IsUnramifiedAtInfinitePlaces K L], IsCyclicAlgebra σ (m + 1) →
  ∀ f : ∀ a : InfinitePlace K, C_c(GeneralLinear n a.Completion, ℂ),
    (∀ a, IsSmoothInfiniteLocalTest a (f a)) →
    ∃ T : MatchedAdelicArchimedeanSmoothing K L n σ m μF,
      (∀ a, T.lower 0 a = infiniteCompactConvolutionPower a n (μF a) (f a) m) ∧
      (∀ (a : InfinitePlace K) (q : InfinitePlacesAbove L a),
        T.upper 0 q.1 = infiniteUpperTest K L a n (f a) q) ∧
      (∀ k a, T.lower k a = infiniteCompactConvolutionPower a n (μF a) (T.lower 0 a) k) ∧
      ∀ k w, haveI := T.μL_isHaar w
        T.upper k w = infiniteCompactConvolutionPower w n (T.μL w) (T.upper 0 w) k

theorem matchedAdelicArchimedeanSmoothing (σ : L ≃ₐ[K] L) (m : ℕ)
    (μF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
    [∀ a, (μF a).IsHaarMeasure] : MatchedAdelicArchimedeanSmoothingStatement K L n σ m μF := by
  intro hRam hσ f hf
  choose μE hE ν hν hprod h using fun a =>
    splitArchimedeanSmoothingTests K L a n σ m (μF a) (f a) hσ (hf a)
  let μ (w : InfinitePlace L) : Measure (GeneralLinear n w.Completion) :=
    fromAbove K L (D := fun w => Measure (GeneralLinear n w.Completion)) ν w
  let : ∀ w, (μ w).IsHaarMeasure := fun w =>
    hν (w.comap (algebraMap K L)) ⟨w, ⟨rfl⟩⟩
  let b (a : InfinitePlace K) := infiniteCompactConvolutionPower a n (μF a) (f a) m
  let g (w : InfinitePlace L) : C_c(GeneralLinear n w.Completion, ℂ) :=
    fromAbove K L (D := fun w => C_c(GeneralLinear n w.Completion, ℂ))
      (fun a => infiniteUpperTest K L a n (f a)) w
  let aF (k : ℕ) (a : InfinitePlace K) := infiniteCompactConvolutionPower a n (μF a) (b a) k
  let aE (k : ℕ) (w : InfinitePlace L) := infiniteCompactConvolutionPower w n (μ w) (g w) k
  have hpow (k : ℕ) (a : InfinitePlace K) (q : InfinitePlacesAbove L a) :
      aE k q.1 = infiniteCompactConvolutionPower q.1 n (ν a q)
        (infiniteUpperTest K L a n (f a) q) k := by
    let : (ν a q).IsHaarMeasure := hν a q
    simp only [aE, μ, g, fromAbove_apply K L]
  have h₀ {F : Type u} [Field F] (a : InfinitePlace F)
      (ρ : Measure (GeneralLinear n a.Completion)) [ρ.IsHaarMeasure]
      (f₀ : C_c(GeneralLinear n a.Completion, ℂ)) :
      infiniteCompactConvolutionPower a n ρ f₀ 0 = f₀ := by
    ext x
    exact congrFun (positiveConvolutionPower_zero ρ (f₀ : GeneralLinear n a.Completion → ℂ)) x
  have hg (a : InfinitePlace K) (q : InfinitePlacesAbove L a) :
      g q.1 = infiniteUpperTest K L a n (f a) q :=
    fromAbove_apply K L (D := fun w => C_c(GeneralLinear n w.Completion, ℂ))
      (fun a => infiniteUpperTest K L a n (f a)) a q
  refine ⟨{
    μE := μE, μE_isHaar := hE
    μL := μ, μL_isHaar := fun w => hν (w.comap (algebraMap K L)) ⟨w, ⟨rfl⟩⟩
    μE_map := ?map
    νF := infiniteAdelicProductHaar K n μF, νE := infiniteAdelicProductHaar L n μ
    νF_eq := rfl, νE_eq := rfl
    νF_isHaar := isHaarMeasure_infiniteAdelicProductHaar K n μF
    νE_isHaar := isHaarMeasure_infiniteAdelicProductHaar L n μ
    lower := aF, upper := aE
    lower_smooth := fun k a => (h a k).1
    upper_smooth := ?us, lower_conv := ?lc, upper_conv := ?uc, matching := ?mt },
    fun a => h₀ a (μF a) (b a), fun a q => (h₀ q.1 (μ q.1) (g q.1)).trans (hg a q),
    fun k a => ?lp, fun k w => ?up⟩
  case lp =>
    change aF k a = infiniteCompactConvolutionPower a n (μF a) (aF 0 a) k
    rw [show aF 0 a = b a from h₀ a (μF a) (b a)]
  case up =>
    change aE k w = infiniteCompactConvolutionPower w n (μ w) (aE 0 w) k
    rw [show aE 0 w = g w from h₀ w (μ w) (g w)]
  case map =>
    intro a
    have hμ : (fun q : InfinitePlacesAbove L a => μ q.1) = ν a :=
      funext fun q => fromAbove_apply K L
        (D := fun w => Measure (GeneralLinear n w.Completion)) ν a q
    rw [hμ]
    exact hprod a
  case us =>
    intro k w
    let a := w.comap (algebraMap K L)
    let q : InfinitePlacesAbove L a := ⟨w, ⟨rfl⟩⟩
    have hw := (h a k).2.1 q
    change IsSmoothInfiniteLocalTest q.1 (aE k q.1)
    rw [hpow k a q]
    exact hw
  case lc =>
    intro k
    simpa only [aF, h₀] using convolution_archimedeanTensorTest K n μF b k
  case uc =>
    intro k
    simpa only [aE, h₀] using convolution_archimedeanTensorTest L n μ g k
  case mt =>
    intro k a
    have he (x : GeneralLinear n (E∞ a)) :
        (∏ q : InfinitePlacesAbove L a, aE k q.1 (infiniteWeilMatrixCoordinates K L a n x q)) =
        ∏ q : InfinitePlacesAbove L a, infiniteCompactConvolutionPower q.1 n (ν a q)
          (infiniteUpperTest K L a n (f a) q) k (infiniteWeilMatrixCoordinates K L a n x q) := by
      apply Finset.prod_congr rfl
      intro q _
      exact congrArg (fun ψ : C_c(_, ℂ) => ψ (infiniteWeilMatrixCoordinates K L a n x q))
        (hpow k a q)
    simpa only [he] using (h a k).2.2

/-- Simultaneously matched archimedean tensor tests for all smoothing exponents,
with a single archimedean convolution realizing each successor on both sides. -/
structure MatchedAdelicArchimedeanConvolutionFamily
    (σ : L ≃ₐ[K] L) (m : ℕ) (μF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
    where
  μE : ∀ a : InfinitePlace K, Measure (GeneralLinear n (E∞ a))
  μE_isHaar : ∀ a, (μE a).IsHaarMeasure
  νF : Measure K∞
  νE : Measure L∞
  νF_isHaar : νF.IsHaarMeasure
  νE_isHaar : νE.IsHaarMeasure
  lower : ℕ → ∀ a : InfinitePlace K, C_c(GeneralLinear n a.Completion, ℂ)
  upper : ℕ → ∀ w : InfinitePlace L, C_c(GeneralLinear n w.Completion, ℂ)
  lower_smooth : ∀ k a, IsSmoothInfiniteLocalTest a (lower k a)
  upper_smooth : ∀ k w, IsSmoothInfiniteLocalTest w (upper k w)
  lower_conv : ∀ k, convolutionIntegral νF (archimedeanTensorTest K n (lower 0))
    (archimedeanTensorTest K n (lower k)) = (archimedeanTensorTest K n (lower (k + 1)))
  upper_conv : ∀ k, convolutionIntegral νE (archimedeanTensorTest L n (upper 0))
    (archimedeanTensorTest L n (upper k)) = (archimedeanTensorTest L n (upper (k + 1)))
  matching : ∀ k (a : InfinitePlace K),
    AreConcordant (localGalois K L σ (.inl a)) (m + 1) (μF a) (μE a)
      (fun x => ∏ q : InfinitePlacesAbove L a,
        upper k q.1 (infiniteWeilMatrixCoordinates K L a n x q)) (lower k a)

/-- In a cyclic extension unramified at infinity, any smooth compact family of seed
tests on the base completions gives such a matched adelic archimedean family. -/
def MatchedAdelicArchimedeanConvolutionFamilyStatement (σ : L ≃ₐ[K] L) (m : ℕ)
    (μF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
    [∀ a, (μF a).IsHaarMeasure] : Prop :=
  IsUnramifiedAtInfinitePlaces K L → IsCyclicAlgebra σ (m + 1) →
  ∀ f : ∀ a : InfinitePlace K, C_c(GeneralLinear n a.Completion, ℂ),
    (∀ a, IsSmoothInfiniteLocalTest a (f a)) →
    Nonempty (MatchedAdelicArchimedeanConvolutionFamily K L n σ m μF)

theorem matchedAdelicArchimedeanConvolutionFamily (σ : L ≃ₐ[K] L) (m : ℕ)
    (μF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
    [∀ a, (μF a).IsHaarMeasure] : MatchedAdelicArchimedeanConvolutionFamilyStatement K L n σ m μF := by
  intro hRam hσ f hf
  let := hRam
  choose μE hE ν hν hprod h using fun a =>
    splitArchimedeanSmoothingTests K L a n σ m (μF a) (f a) hσ (hf a)
  let μ (w : InfinitePlace L) : Measure (GeneralLinear n w.Completion) :=
    fromAbove K L (D := fun w => Measure (GeneralLinear n w.Completion)) ν w
  let : ∀ w, (μ w).IsHaarMeasure := fun w =>
    hν (w.comap (algebraMap K L)) ⟨w, ⟨rfl⟩⟩
  let b (a : InfinitePlace K) := infiniteCompactConvolutionPower a n (μF a) (f a) m
  let g (w : InfinitePlace L) : C_c(GeneralLinear n w.Completion, ℂ) :=
    fromAbove K L (D := fun w => C_c(GeneralLinear n w.Completion, ℂ))
      (fun a => infiniteUpperTest K L a n (f a)) w
  let aF (k : ℕ) (a : InfinitePlace K) := infiniteCompactConvolutionPower a n (μF a) (b a) k
  let aE (k : ℕ) (w : InfinitePlace L) := infiniteCompactConvolutionPower w n (μ w) (g w) k
  have hpow (k : ℕ) (a : InfinitePlace K) (q : InfinitePlacesAbove L a) :
      aE k q.1 = infiniteCompactConvolutionPower q.1 n (ν a q)
        (infiniteUpperTest K L a n (f a) q) k := by
    let : (ν a q).IsHaarMeasure := hν a q
    simp only [aE, μ, g, fromAbove_apply K L]
  have h₀ {F : Type u} [Field F] (a : InfinitePlace F)
      (ρ : Measure (GeneralLinear n a.Completion)) [ρ.IsHaarMeasure]
      (f₀ : C_c(GeneralLinear n a.Completion, ℂ)) :
      infiniteCompactConvolutionPower a n ρ f₀ 0 = f₀ := by
    ext x
    exact congrFun (positiveConvolutionPower_zero ρ (f₀ : GeneralLinear n a.Completion → ℂ)) x
  refine ⟨{
    μE := μE, μE_isHaar := hE
    νF := infiniteAdelicProductHaar K n μF, νE := infiniteAdelicProductHaar L n μ
    νF_isHaar := isHaarMeasure_infiniteAdelicProductHaar K n μF
    νE_isHaar := isHaarMeasure_infiniteAdelicProductHaar L n μ
    lower := aF, upper := aE
    lower_smooth := fun k a => (h a k).1
    upper_smooth := ?_, lower_conv := ?_, upper_conv := ?_, matching := ?_ }⟩
  · intro k w
    let a := w.comap (algebraMap K L)
    let q : InfinitePlacesAbove L a := ⟨w, ⟨rfl⟩⟩
    have hw := (h a k).2.1 q
    change IsSmoothInfiniteLocalTest q.1 (aE k q.1)
    rw [hpow k a q]
    exact hw
  · intro k
    simpa only [aF, h₀] using convolution_archimedeanTensorTest K n μF b k
  · intro k
    simpa only [aE, h₀] using convolution_archimedeanTensorTest L n μ g k
  · intro k a
    have he (x : GeneralLinear n (E∞ a)) :
        (∏ q : InfinitePlacesAbove L a, aE k q.1 (infiniteWeilMatrixCoordinates K L a n x q)) =
        ∏ q : InfinitePlacesAbove L a, infiniteCompactConvolutionPower q.1 n (ν a q)
          (infiniteUpperTest K L a n (f a) q) k (infiniteWeilMatrixCoordinates K L a n x q) := by
      apply Finset.prod_congr rfl
      intro q _
      exact congrArg (fun ψ : C_c(_, ℂ) => ψ (infiniteWeilMatrixCoordinates K L a n x q))
        (hpow k a q)
    simpa only [he] using (h a k).2.2

end Matching

end Langlands.TraceFormula
