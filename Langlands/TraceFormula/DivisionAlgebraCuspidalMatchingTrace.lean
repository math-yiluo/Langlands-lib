import Langlands.TraceFormula.DivisionAlgebraMatchingTrace
import Langlands.TraceFormula.DivisionAlgebraCuspidalRangeProductTraceComparisonStatement

/-! # Matching cuspidal restricted tests in the canonical quotient -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GeneralLinearLocalChart
open Langlands.Analysis.OperatorIdeals Langlands.JacquetLanglands
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.BaseChange (HasVanishingConstantTerms IsEllipticSupported)
open Langlands.Global.RestrictionSplitCentre
open Langlands.Hecke

variable {E : Type} [Field E] [NumberField E] (A : Type) [Ring A] [Algebra E A]
  [FiniteDimensional E A] {r : ℕ} {p₁ p₂ : Langlands.Global.FinitePlace E}

local instance cuspidalMatchingTraceGeneralLinearIsAffine (E : Type) [Field E] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of E)

local instance cuspidalMatchingTraceGeneralLinearSmooth (E : Type) [Field E] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of E)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of E)

local instance cuspidalMatchingTraceMatrixMeasurable (n : ℕ) (p : Langlands.Global.FinitePlace E) :
    MeasurableSpace (Langlands.GeneralLinear n (FiniteCompletion E p)) := borel _

local instance cuspidalMatchingTraceMatrixBorel (n : ℕ) (p : Langlands.Global.FinitePlace E) :
    BorelSpace (Langlands.GeneralLinear n (FiniteCompletion E p)) := ⟨rfl⟩

local notation "P" => Langlands.Global.FinitePlace E
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)
local notation "Dₚ" => fun p : P => PlaceGroupPoints E D (Sum.inr p)
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)
local notation "Mₚ" => fun p : P => Langlands.GeneralLinear (r + 1) (FiniteCompletion E p)

section Matching

variable {Δ₁ Δ₂ : Type} [DivisionRing Δ₁] [DivisionRing Δ₂]
  [Algebra (FiniteCompletion E p₁) Δ₁] [Algebra (FiniteCompletion E p₂) Δ₂]
  [FiniteDimensional (FiniteCompletion E p₁) Δ₁] [FiniteDimensional (FiniteCompletion E p₂) Δ₂]
  [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
  [TopologicalSpace Δ₁] [TopologicalSpace Δ₂]
  [IsModuleTopology (FiniteCompletion E p₁) Δ₁] [IsModuleTopology (FiniteCompletion E p₂) Δ₂]

local instance cuspidalMeasurableLeft : MeasurableSpace Δ₁ˣ := borel _
local instance cuspidalMeasurableRight : MeasurableSpace Δ₂ˣ := borel _
local instance cuspidalBorelLeft : BorelSpace Δ₁ˣ := ⟨rfl⟩
local instance cuspidalBorelRight : BorelSpace Δ₂ˣ := ⟨rfl⟩

open FiniteAlgebraUnits.PlaceChart

/-- At the cuspidal place, the split test has vanishing constant terms and the
pair has matching regular orbital integrals. -/
def IsCuspidalMatchingTestPair {p : P} {Δ : Type} [DivisionRing Δ]
    [Algebra (FiniteCompletion E p) Δ] [FiniteDimensional (FiniteCompletion E p) Δ]
    [Algebra.IsCentral (FiniteCompletion E p) Δ] [TopologicalSpace Δ] [IsTopologicalRing Δ]
    [MeasurableSpace Δˣ] [BorelSpace Δˣ]
    (mu : Measure (Mₚ p)) (ν : Measure Δˣ) (f : SchwartzBruhat (Mₚ p))
    (g : SchwartzBruhat Δˣ) : Prop :=
  HasVanishingConstantTerms (f : Mₚ p → ℂ) ∧ AreMatching mu ν (f : Mₚ p → ℂ) (g : Δˣ → ℂ)

/-- The product trace identity specialized to the restricted tests assembled in the
two groups. Both integrated operators use the canonical quotient model. -/
def DivisionAlgebraTraceData.HasCuspidalMatchingTraces
    (C : DivisionAlgebraTraceData A r p₁ p₂)
    (hPD : ParabolicDynamicStatement.{0}) (hD : IsConnectedReductive D) (hG : IsConnectedReductive GLₙ)
    (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
    (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
    (μ₁ : Measure (Mₚ p₁)) (ν₁ : Measure Δ₁ˣ)
    (μ₂ : Measure (Mₚ p₂)) (ν₂ : Measure Δ₂ˣ) : Prop :=
  haveI := IsModuleTopology.isTopologicalRing (FiniteCompletion E p₁) Δ₁
  haveI := IsModuleTopology.isTopologicalRing (FiniteCompletion E p₂) Δ₂
  ∀ S : Finset P, C.exceptional ⊆ S →
  ∀ (fInf : ArchimedeanGL.SmoothCompactKernel E (r + 1))
    (floc : ∀ p : P, SchwartzBruhat (Mₚ p))
    (f₁ : SchwartzBruhat Δ₁ˣ) (f₂ : SchwartzBruhat Δ₂ˣ),
    IsCuspidalMatchingTestPair μ₁ ν₁ (floc p₁) f₁ →
    IsRegularMatchingTestPair μ₂ ν₂ (floc p₂) f₂ →
    let fs := generalLinearLocalTests floc
    let gs := divisionLocalTests A C.split floc
      (TestFunction.pullback (placeChart A p₁ t₁).toHomeomorph f₁)
      (TestFunction.pullback (placeChart A p₂ t₂).toHomeomorph f₂)
    let f := restrictedAdelicTest (integralOpenSubgroup E r) S
      (fun x => fInf.1.1 (GeneralLinearGroupPoints.infiniteHomeomorph E (r + 1) x)) fs
    let g := restrictedAdelicTest C.level S
      (fun x => fInf.1.1 (finiteAlgebraInfiniteChart A C.infinite x)) gs
    ∃ (hg : Integrable g (Measure.haar : Measure (AdelicGroupPoints E D)))
      (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints E GLₙ))),
      IsTraceClass (canonicalIntegratedAction E D hD g hg) ∧
      IsTraceClass (canonicalIntegratedAction E GLₙ hG f hf) ∧
      (operatorTrace (canonicalIntegratedAction E D hD g hg) =
        (C.scale : ℂ) * operatorTrace (canonicalIntegratedAction E GLₙ hG f hf)) ∧
      ∀ x, canonicalIntegratedAction E GLₙ hG f hf x ∈
        canonicalFullAEL2CuspidalSubmodule E GLₙ centralSplitTorusCharacter hPD hG

/-- Apply the product comparison to the restricted tests with the supplied finite and
archimedean pullbacks. -/
theorem exists_cuspidalDivisionAlgebraTraceData
    [Algebra.IsCentral E A] (hM : DivisionAlgebraCuspidalRangeProductTraceComparisonStatement)
    (hdim : Module.finrank E A = (r + 1) ^ 2) (hPD : ParabolicDynamicStatement.{0})
    (hD : IsConnectedReductive D)
    (hG : IsConnectedReductive GLₙ) (hne : p₁ ≠ p₂)
    (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
    (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
    (μ₁ : Measure (Mₚ p₁)) [μ₁.IsHaarMeasure] (ν₁ : Measure Δ₁ˣ) [ν₁.IsHaarMeasure]
    (μ₂ : Measure (Mₚ p₂)) [μ₂.IsHaarMeasure] (ν₂ : Measure Δ₂ˣ) [ν₂.IsHaarMeasure]
    (hs : ∀ p : P, p ≠ p₁ → p ≠ p₂ →
      Nonempty (FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
        Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)))
    (hsInf : Nonempty (InfiniteAdeleRing E ⊗[E] A ≃ₐ[InfiniteAdeleRing E]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (InfiniteAdeleRing E))) :
    ∃ C : DivisionAlgebraTraceData A r p₁ p₂, C.HasCuspidalMatchingTraces A hPD hD hG t₁ t₂ μ₁ ν₁ μ₂ ν₂ := by
  obtain ⟨S₀, s, sInf, U, c, h₁, h₂, hc, hU, hUae, hUc, hUs, htrace⟩ :=
    hM E A (r + 1) hdim hPD hD hG p₁ p₂ hne Δ₁ t₁ Δ₂ t₂ μ₁ ν₁ μ₂ ν₂ hs hsInf
  let U' (p : P) : OpenSubgroup (Dₚ p) := ⟨U (.inr p), (hUc p).1⟩
  let C : DivisionAlgebraTraceData A r p₁ p₂ :=
    { exceptional := S₀
      left_mem := h₁
      right_mem := h₂
      split := s
      infinite := sInf
      level := U'
      compact := fun p => (hUc p).2
      integral := hU
      almostAll := hUae
      level_split := fun p hp₁ hp₂ hp => hUs p hp₁ hp₂ hp
      scale := c
      scale_pos := hc }
  refine ⟨C, ?_⟩
  intro S hS fInf floc f₁ f₂ hleft hright
  let l : SchwartzBruhat (Dₚ p₁) := TestFunction.pullback (placeChart A p₁ t₁).toHomeomorph f₁
  let q : SchwartzBruhat (Dₚ p₂) := TestFunction.pullback (placeChart A p₂ t₂).toHomeomorph f₂
  let gs : ∀ p : P, SchwartzBruhat (Dₚ p) := divisionLocalTests A s floc l q
  have hl (x : Dₚ p₁) : gs p₁ x =
      f₁ (Units.mapEquiv t₁.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv E A p₁ x)) := by
    change divisionLocalTests A s floc l q p₁ x = _
    unfold divisionLocalTests
    rw [withDistinguishedFactors_left]
    rfl
  have hr (x : Dₚ p₂) : gs p₂ x =
      f₂ (Units.mapEquiv t₂.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv E A p₂ x)) := by
    change divisionLocalTests A s floc l q p₂ x = _
    unfold divisionLocalTests
    rw [withDistinguishedFactors_right _ _ _ hne.symm]
    rfl
  have hother (p : P) (hp₁ : p ≠ p₁) (hp₂ : p ≠ p₂) (x : Dₚ p) : gs p x =
      floc p (Units.mapEquiv (s p hp₁ hp₂).toRingEquiv.toMulEquiv
        (finiteAlgebraPlaceUnitEquiv E A p x)) := by
    change divisionLocalTests A s floc l q p x = _
    unfold divisionLocalTests
    rw [withDistinguishedFactors_other _ _ _ hp₁ hp₂]
    rfl
  exact (htrace S hS fInf floc f₁ f₂ hleft.1 hright.1 hright.2.1
    hleft.2 hright.2.2 (fun p x => gs p x) hl hr (fun p _ => hother p) _ _
    (isAdelicInfiniteFactorization_generalLinear S fInf floc)
    (isAdelicInfiniteFactorization_division A U' S sInf fInf gs)).2.2

end Matching

end Langlands.TraceFormula
