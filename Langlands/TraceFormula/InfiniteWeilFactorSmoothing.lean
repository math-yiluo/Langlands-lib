import Langlands.TraceFormula.WeilAdelicLocalCoordinates
import Langlands.TraceFormula.FiniteProductSmoothingPowers
import Langlands.Global.AdelicSpaceLocalFields
import Langlands.Group.GL.FiniteProductCartan

/-! # Smoothing in the actual infinite factors of Weil restriction -/

noncomputable section

open MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.BaseChange
open scoped CompactlySupported NumberField.LiesOver InfiniteExtension

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxHeartbeats 1900000

private theorem exists_pi_haar_of_isHaarMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)]
    [∀ i, SecondCountableTopology (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
    (ν : Measure (∀ i, G i)) [ν.IsHaarMeasure] :
    ∃ (μ : ∀ i, Measure (G i)), (∀ i, (μ i).IsHaarMeasure) ∧ ν = Measure.pi μ := by
  classical
  let μ₀ (i : ι) : Measure (G i) := Measure.haar
  let c := Measure.haarScalarFactor ν (Measure.pi μ₀)
  have hc : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure ν (Measure.pi μ₀)).ne'
  let i₀ : ι := Classical.choice inferInstance
  let μ (i : ι) := (if i = i₀ then c else 1) • μ₀ i
  have hμ (i : ι) : (μ i).IsHaarMeasure := by
    dsimp only [μ]
    split_ifs with h
    · exact Measure.IsHaarMeasure.nnreal_smul _ hc
    · rw [one_smul]
      infer_instance
  let : ∀ i, (μ i).IsHaarMeasure := hμ
  refine ⟨μ, hμ, ?_⟩
  rw [Measure.isMulLeftInvariant_eq_smul ν (Measure.pi μ₀)]
  symm
  apply Measure.pi_eq
  intro s _
  have hpoint (i : ι) : μ i (s i) = (if i = i₀ then (c : ENNReal) else 1) * μ₀ i (s i) := by
    by_cases hi : i = i₀ <;> simp [μ, hi]
  rw [Measure.coe_nnreal_smul_apply, Measure.pi_pi]
  simp_rw [hpoint]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']

universe u

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (a : InfinitePlace K) (n : ℕ)

set_option hygiene false in
local notation "E∞" => LocalBaseChangeAlgebra K L (.inl a)
set_option hygiene false in
local notation "Places" => InfinitePlacesAbove L a

local instance infiniteFactorsAlgebra : Algebra a.Completion E∞ := LocalBaseChangeAlgebra.algebra K L (.inl a)
local instance infiniteFactorsBaseNormedField : NontriviallyNormedField a.Completion :=
  AdelicSpaceLocalFields.infiniteNormedField K a
local instance infiniteFactorsUpperNormedField (q : Places) : NontriviallyNormedField q.1.Completion :=
  AdelicSpaceLocalFields.infiniteNormedField L q.1
local instance infiniteFactorsModuleTopology (q : Places) : IsModuleTopology a.Completion q.1.Completion :=
  isModuleTopologyOfFiniteDimensional

/-- Entrywise comparison between the completed Weil algebra and the actual upper
completion matrix groups at an infinite base place. -/
def infiniteWeilMatrixCoordinates : GeneralLinear n E∞ ≃ₜ*
    ∀ q : Places, GeneralLinear n q.1.Completion :=
  let e : E∞ ≃ₐ[a.Completion] (∀ q : Places, q.1.Completion) :=
    infiniteTensorEquiv (L := L) a
  Langlands.GeneralLinear.generalLinearEquivPi n e.toRingEquiv
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
    (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap)

@[simp] theorem infiniteWeilMatrixCoordinates_apply (x : GeneralLinear n E∞) (q : Places) :
    infiniteWeilMatrixCoordinates K L a n x q =
      Matrix.GeneralLinearGroup.map (infiniteWeilCoefficient K L a q) x := by
  apply Units.ext
  rfl

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (m : ℕ) :
    MeasurableSpace (GeneralLinear m R) := borel _
private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (m : ℕ) :
    BorelSpace (GeneralLinear m R) := ⟨rfl⟩

/-- For any Haar measure on the completed Weil group at an infinite place, one can
choose Haar measures on the actual upper factors so convolution powers of a tensor
coincide with the tensors of the local convolution powers. -/
def InfiniteWeilFactorSmoothingStatement (μE : Measure (GeneralLinear n E∞)) [μE.IsHaarMeasure]
    (f : ∀ q : Places, C_c(GeneralLinear n q.1.Completion, ℂ)) : Prop :=
  let e := infiniteWeilMatrixCoordinates K L a n
  ∃ (μ : ∀ q : Places, Measure (GeneralLinear n q.1.Completion))
      (hμ : ∀ q, (μ q).IsHaarMeasure),
    letI := hμ
    μE.map e = Measure.pi μ ∧
    ∀ k : ℕ, positiveConvolutionPower μE (fun x => ∏ q, f q (e x q)) k =
      fun x => ∏ q, positiveConvolutionPower (μ q) (f q) k (e x q)

theorem infiniteWeilFactorSmoothing (μE : Measure (GeneralLinear n E∞)) [μE.IsHaarMeasure]
    (f : ∀ q : Places, C_c(GeneralLinear n q.1.Completion, ℂ)) :
    InfiniteWeilFactorSmoothingStatement K L a n μE f := by
  let e := infiniteWeilMatrixCoordinates K L a n
  let N (q : Places) := Matrix (Fin n) (Fin n) q.1.Completion
  let : ∀ q : Places, LocallyCompactSpace (N q) := fun _ =>
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → _))
  let : ∀ q : Places, LocallyCompactSpace (GeneralLinear n q.1.Completion) := fun q =>
    inferInstanceAs (LocallyCompactSpace (N q)ˣ)
  let : ∀ q : Places, SecondCountableTopology q.1.Completion := fun q =>
    infiniteCompletion_secondCountableTopology L q.1
  let : ∀ q : Places, SecondCountableTopology (N q) := fun _ =>
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → _))
  let : ∀ q : Places, SecondCountableTopology (N q)ᵐᵒᵖ := fun q =>
    (MulOpposite.opHomeomorph (M := N q)).symm.secondCountableTopology
  let : ∀ q : Places, SecondCountableTopology (GeneralLinear n q.1.Completion) := fun _ =>
    Units.isInducing_embedProduct.secondCountableTopology
  have hne : Nonempty Places := by
    obtain ⟨q, hq⟩ := NumberField.InfinitePlace.comap_surjective (K := L) a
    refine ⟨⟨q, ⟨?_⟩⟩⟩
    rw [← hq]
    ext x
    rfl
  let : Nonempty Places := hne
  let : LocallyCompactSpace (GeneralLinear n E∞) := e.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let : SecondCountableTopology (GeneralLinear n E∞) := e.toHomeomorph.isInducing.secondCountableTopology
  let ν := μE.map e
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μE
  obtain ⟨μ, hμ, he⟩ := exists_pi_haar_of_isHaarMeasure ν
  let : ∀ q, (μ q).IsHaarMeasure := hμ
  exact ⟨μ, hμ, he, finiteProductSmoothingPowers μ μE e (fun q => f q) he
    (fun q => (f q).continuous) (fun q => (f q).hasCompactSupport)⟩

end Langlands.TraceFormula
