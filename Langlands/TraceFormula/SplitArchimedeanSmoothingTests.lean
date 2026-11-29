import Langlands.TraceFormula.InfiniteWeilFactorSmoothing
import Langlands.TraceFormula.InfiniteActualFactorConcordance
import Langlands.TraceFormula.UnramifiedInfiniteSmoothTransport

/-! # Smooth matched convolution powers on actual infinite completions -/

noncomputable section

universe u

open MeasureTheory
open NumberField
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Langlands.Global hiding InfinitePlace
open Langlands.Global.AdelicFunctoriality Langlands.BaseChange Langlands.Hecke
open Langlands.Archimedean
open scoped CompactlySupported ContDiff Manifold Matrix.Norms.Operator NumberField.LiesOver

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxHeartbeats 1900000

private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (m : ℕ) :
    MeasurableSpace (GeneralLinear m R) := borel _
private local instance {R : Type*} [CommRing R] [TopologicalSpace R] (m : ℕ) :
    BorelSpace (GeneralLinear m R) := ⟨rfl⟩

private local instance {F : Type u} [Field F] (a : InfinitePlace F) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n a.Completion) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) a.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → a.Completion))
  infer_instance

private local instance {F : Type u} [Field F] (a : InfinitePlace F) (n : ℕ) :
    SecondCountableTopology (GeneralLinear n a.Completion) := by
  let : SecondCountableTopology a.Completion := infiniteCompletion_secondCountableTopology F a
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) a.Completion) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → a.Completion))
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) a.Completion)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

private theorem contMDiff_convolution_power_comp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] [LocallyCompactSpace Aˣ] [SecondCountableTopology Aˣ]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (e : Aˣ ≃ₜ* G) (μ : Measure G) [μ.IsHaarMeasure] (f : C_c(G, ℂ))
    (hf : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, ℂ) ∞ (f ∘ e)) (k : ℕ) :
    ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, ℂ) ∞ (positiveConvolutionPower μ f k ∘ e) := by
  let ν := μ.map e.symm
  let : ν.IsHaarMeasure := e.symm.isHaarMeasure_map μ
  have hν : ν.map e = μ := MeasurableEquiv.map_map_symm e.toHomeomorph.toMeasurableEquiv
  let f₀ : smoothCompactKernels A Aˣ :=
    ⟨f ∘ e, hf, f.hasCompactSupport.comp_homeomorph e.toHomeomorph⟩
  induction k with
  | zero => simpa only [positiveConvolutionPower_zero] using hf
  | succ k ih =>
    have hs := (positiveConvolutionPower_continuous_hasCompactSupport μ f.continuous
      f.hasCompactSupport k).2
    let fh : smoothCompactKernels A Aˣ :=
      ⟨positiveConvolutionPower μ f k ∘ e, ih, hs.comp_homeomorph e.toHomeomorph⟩
    apply (gardingKernelConvolution ν f₀ fh).property.1.congr
    intro x
    change positiveConvolutionPower μ f (k + 1) (e x) =
      convolutionIntegral ν (f ∘ e) (positiveConvolutionPower μ f k ∘ e) x
    rw [positiveConvolutionPower_succ μ (f := (f : G → ℂ)) f.continuous f.hasCompactSupport,
      convolutionIntegral_comp_continuousMulEquiv e, hν]

section SmoothPowers

variable {F : Type u} [Field F]
  (a : InfinitePlace F) (n : ℕ)

/-- A compactly supported continuous version of the positive convolution power
on the actual infinite completion. -/
def infiniteCompactConvolutionPower (μ : Measure (GeneralLinear n a.Completion))
    [μ.IsHaarMeasure] (f : C_c(GeneralLinear n a.Completion, ℂ)) (k : ℕ) :
    C_c(GeneralLinear n a.Completion, ℂ) :=
  let h := positiveConvolutionPower_continuous_hasCompactSupport μ f.continuous
    f.hasCompactSupport k
  ⟨⟨positiveConvolutionPower μ f k, h.1⟩, h.2⟩

@[simp] theorem infiniteCompactConvolutionPower_apply (μ : Measure (GeneralLinear n a.Completion))
    [μ.IsHaarMeasure] (f : C_c(GeneralLinear n a.Completion, ℂ)) (k : ℕ)
    (x : GeneralLinear n a.Completion) :
    infiniteCompactConvolutionPower a n μ f k x = positiveConvolutionPower μ f k x := rfl

/-- Convolution powers preserve smoothness in the actual real or complex completion chart. -/
theorem isSmoothInfiniteLocalTest_infiniteCompactConvolutionPower
    (μ : Measure (GeneralLinear n a.Completion)) [μ.IsHaarMeasure]
    (f : C_c(GeneralLinear n a.Completion, ℂ)) (hf : IsSmoothInfiniteLocalTest a f) (k : ℕ) :
    IsSmoothInfiniteLocalTest a (infiniteCompactConvolutionPower a n μ f k) := by
  constructor
  · intro hr
    let e := generalLinearRingEquiv (n := n) (ringEquivRealOfIsReal hr).symm
      (isometryEquivRealOfIsReal hr).symm.continuous (isometryEquivRealOfIsReal hr).continuous
    change ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, ℂ) ∞
      (positiveConvolutionPower μ f k ∘ e)
    exact contMDiff_convolution_power_comp e μ f (hf.1 hr) k
  · intro hc
    let e := generalLinearRingEquiv (n := n) (ringEquivComplexOfIsComplex hc).symm
      (isometryEquivComplexOfIsComplex hc).symm.continuous (isometryEquivComplexOfIsComplex hc).continuous
    change ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, ℂ) ∞
      (positiveConvolutionPower μ f k ∘ e)
    exact contMDiff_convolution_power_comp e μ f (hf.2 hc) k

end SmoothPowers

section MatchedPowers

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsUnramifiedAtInfinitePlaces K L]
  (a : InfinitePlace K) (n : ℕ)

set_option hygiene false in
local notation "E∞" => LocalBaseChangeAlgebra K L (.inl a)
set_option hygiene false in
local notation "Places" => InfinitePlacesAbove L a

local instance splitArchimedeanSmoothingAlgebra : Algebra a.Completion E∞ :=
  LocalBaseChangeAlgebra.algebra K L (.inl a)
local instance splitArchimedeanSmoothingField : Field (placeCompletion K (.inl a)) :=
  inferInstanceAs (Field a.Completion)
local instance splitArchimedeanSmoothingDivisionRing :
    IsTopologicalDivisionRing (placeCompletion K (.inl a)) :=
  inferInstanceAs (IsTopologicalDivisionRing a.Completion)

/-- A test pulled back to an actual completion above an unramified place. -/
def infiniteUpperTest (f : C_c(GeneralLinear n a.Completion, ℂ))
    (q : Places) : C_c(GeneralLinear n q.1.Completion, ℂ) :=
  let e := (infiniteUnramifiedGL a q.1 (NumberField.InfinitePlace.isUnramified K q.1) n).symm
  ⟨⟨f ∘ e, f.continuous.comp e.continuous⟩, f.hasCompactSupport.comp_homeomorph e.toHomeomorph⟩

/-- With fixed Haar measures, the actual upper local smooth convolution powers
and the lower smooth powers of the ordered convolution are concordant. -/
def SplitArchimedeanSmoothingTestsStatement (σ : L ≃ₐ[K] L) (m : ℕ)
    (μF : Measure (GeneralLinear n a.Completion)) [μF.IsHaarMeasure]
    (f : C_c(GeneralLinear n a.Completion, ℂ)) : Prop :=
  IsCyclicAlgebra σ (m + 1) → IsSmoothInfiniteLocalTest a f →
  ∃ (μE : Measure (GeneralLinear n E∞)) (hμE : μE.IsHaarMeasure)
    (ν : ∀ q : Places, Measure (GeneralLinear n q.1.Completion)) (hν : ∀ q, (ν q).IsHaarMeasure),
    letI := hμE
    letI := hν
    let e := infiniteWeilMatrixCoordinates K L a n
    let b := infiniteCompactConvolutionPower a n μF f m
    μE.map e = Measure.pi ν ∧
    ∀ k : ℕ,
      let bₖ := infiniteCompactConvolutionPower a n μF b k
      let φₖ := fun q : Places => infiniteCompactConvolutionPower q.1 n (ν q)
        (infiniteUpperTest K L a n f q) k
      IsSmoothInfiniteLocalTest a bₖ ∧ (∀ q, IsSmoothInfiniteLocalTest q.1 (φₖ q)) ∧
      AreConcordant (localGalois K L σ (.inl a)) (m + 1) μF μE
        (fun x => ∏ q, φₖ q (e x q)) bₖ

theorem splitArchimedeanSmoothingTests (σ : L ≃ₐ[K] L) (m : ℕ)
    (μF : Measure (GeneralLinear n a.Completion)) [μF.IsHaarMeasure]
    (f : C_c(GeneralLinear n a.Completion, ℂ)) :
    SplitArchimedeanSmoothingTestsStatement K L a n σ m μF f := by
  intro hσ hf
  obtain ⟨μE, hμE, _, _, hmatch⟩ := infiniteActualFactorConcordance K L a n σ m μF f hσ
  let := hμE
  let e := infiniteWeilMatrixCoordinates K L a n
  let g := infiniteUpperTest K L a n f
  obtain ⟨ν, hν, hμ, hfact⟩ := infiniteWeilFactorSmoothing K L a n μE g
  let := hν
  have htest : (fun x => ∏ q, g q (e x q)) = infiniteSplitActualTensor K L a n f := by
    funext x
    apply Finset.prod_congr rfl
    intro q _
    apply congrArg f
    apply Units.ext
    apply Matrix.ext
    intro i j
    rfl
  refine ⟨μE, hμE, ν, hν, hμ, fun k => ⟨?_, ?_, ?_⟩⟩
  · exact isSmoothInfiniteLocalTest_infiniteCompactConvolutionPower a n μF _
      (isSmoothInfiniteLocalTest_infiniteCompactConvolutionPower a n μF f hf m) k
  · intro q
    exact isSmoothInfiniteLocalTest_infiniteCompactConvolutionPower q.1 n (ν q) (g q)
      (isSmoothInfiniteLocalTest_unramified a q.1 (NumberField.InfinitePlace.isUnramified K q.1) n hf) k
  · have hk := hfact k
    rw [htest] at hk
    change AreConcordant (localGalois K L σ (.inl a)) (m + 1) μF μE
      (fun x => ∏ q, positiveConvolutionPower (ν q) (g q) k (e x q))
      (positiveConvolutionPower μF (positiveConvolutionPower μF f m) k)
    rw [← hk]
    exact hmatch k

end MatchedPowers

end Langlands.TraceFormula
