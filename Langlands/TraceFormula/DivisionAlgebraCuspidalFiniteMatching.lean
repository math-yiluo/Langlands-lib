import Langlands.TraceFormula.DivisionAlgebraFiniteMatching

/-! # Finite character products away from the cuspidal place -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2400
set_option maxHeartbeats 2200000

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Automorphic.GeneralLinearLocalChart
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Hecke Langlands.JacquetLanglands
open FiniteAlgebraUnits.PlaceChart (matrixChart placeChart splitChart measurePreserving_splitChart)

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {r : ℕ} {p₁ p₂ : Langlands.Global.FinitePlace E}

local instance cuspidalFiniteMatchingGeneralLinearIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance cuspidalFiniteMatchingGeneralLinearSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

set_option hygiene false in
local notation "P" => Langlands.Global.FinitePlace E
set_option hygiene false in
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis E A)
set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)
local notation "Dₚ" => fun p : P => PlaceGroupPoints E D (Sum.inr p)
local notation "GLₚ" => fun p : P => PlaceGroupPoints E GLₙ (Sum.inr p)
set_option hygiene false in
local notation "Mₚ" => fun p : P => Langlands.GeneralLinear (r + 1) (FiniteCompletion E p)

local instance cuspidalFiniteMatchingMatrixMeasurable (p : P) : MeasurableSpace (Mₚ p) := borel _
local instance cuspidalFiniteMatchingMatrixBorel (p : P) : BorelSpace (Mₚ p) := ⟨rfl⟩

local instance cuspidalFiniteMatchingDivisionTotallyDisconnected (p : P) :
    TotallyDisconnectedSpace (Dₚ p) :=
  FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace A p

local instance cuspidalFiniteMatchingGeneralLinearTotallyDisconnected (p : P) :
    TotallyDisconnectedSpace (GLₚ p) :=
  Langlands.Automorphic.GeneralLinearLocalChart.totallyDisconnectedSpace E r p

variable {Δ₁ Δ₂ : Type} [DivisionRing Δ₁] [DivisionRing Δ₂]
  [Algebra (FiniteCompletion E p₁) Δ₁] [Algebra (FiniteCompletion E p₂) Δ₂]
  [FiniteDimensional (FiniteCompletion E p₁) Δ₁] [FiniteDimensional (FiniteCompletion E p₂) Δ₂]
  [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
  [TopologicalSpace Δ₁] [TopologicalSpace Δ₂]
  [IsModuleTopology (FiniteCompletion E p₁) Δ₁] [IsModuleTopology (FiniteCompletion E p₂) Δ₂]
  [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂]

local instance cuspidalFiniteMatchingLeftMeasurable : MeasurableSpace Δ₁ˣ := borel _
local instance cuspidalFiniteMatchingRightMeasurable : MeasurableSpace Δ₂ˣ := borel _
local instance cuspidalFiniteMatchingLeftBorel : BorelSpace Δ₁ˣ := ⟨rfl⟩
local instance cuspidalFiniteMatchingRightBorel : BorelSpace Δ₂ˣ := ⟨rfl⟩

variable (C : DivisionAlgebraTraceData A r p₁ p₂)
  (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
  (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
  (ν₁ : Measure Δ₁ˣ) (ν₂ : Measure Δ₂ˣ) [ν₁.IsHaarMeasure] [ν₂.IsHaarMeasure]

omit [IsTopologicalRing Δ₁] in
/-- The first division factor is held fixed while the tests at the other
finite places vary. At the second division place use regular transfer. -/
theorem exists_cuspidalMatchingFiniteTests (hne : p₁ ≠ p₂)
    (hd₂ : Module.finrank (FiniteCompletion E p₂) Δ₂ = (r + 1) ^ 2)
    (a₁ : SchwartzBruhat (Mₚ p₁)) (f₁ : SchwartzBruhat Δ₁ˣ)
    (g : ∀ p : P, SchwartzBruhat (Dₚ p))
    (hg₂ : Function.support (g p₂ : Dₚ p₂ → ℂ) ⊆ divisionTestLocus t₁ t₂ p₂) :
    ∃ (floc : ∀ p : P, SchwartzBruhat (Mₚ p)) (f₂ : SchwartzBruhat Δ₂ˣ),
      floc p₁ = a₁ ∧ IsRegularMatchingTestPair (matrixTraceHaar E r p₂) ν₂ (floc p₂) f₂ ∧
      ∀ p ≠ p₁, divisionLocalTests A C.split floc
        (TestFunction.pullback (placeChart A p₁ t₁).toHomeomorph f₁)
        (TestFunction.pullback (placeChart A p₂ t₂).toHomeomorph f₂) p = g p := by
  let e₂ := placeChart A p₂ t₂
  let f₂ := TestFunction.pullback e₂.symm.toHomeomorph (g p₂)
  have hf₂ : IsDivisionRegularSupported (FiniteCompletion E p₂) Δ₂ (f₂ : Δ₂ˣ → ℂ) := by
    intro x hx
    have h := hg₂ (show e₂.symm x ∈ Function.support (g p₂ : Dₚ p₂ → ℂ) from hx)
    rw [divisionTestLocus_right t₁ t₂ hne] at h
    change IsRegular (FiniteCompletion E p₂) Δ₂ (e₂ (e₂.symm x)) at h
    simpa only [e₂.apply_symm_apply] using h
  let : ValuativeRel (FiniteCompletion E p₂) := (CompletionPadic.topologicalData p₂).valuativeRel
  let : IsNonarchimedeanLocalField (FiniteCompletion E p₂) :=
    (CompletionPadic.topologicalData p₂).localField
  let : CharZero (FiniteCompletion E p₂) := Algebra.charZero_of_charZero E _
  obtain ⟨a₂, ha₂, hm₂⟩ := divisionRegularTransfer (FiniteCompletion E p₂) Δ₂ (r + 1) hd₂
    (matrixTraceHaar E r p₂) ν₂ f₂ hf₂
  let a (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) : SchwartzBruhat (Mₚ p) :=
    TestFunction.pullback (matrixChart A p r (C.split p h₁ h₂)).symm.toHomeomorph (g p)
  let floc := withDistinguishedFactors (B := fun p : P => SchwartzBruhat (Mₚ p))
    (i := p₁) (j := p₂) a₁ a₂ a
  have hl : floc p₁ = a₁ := withDistinguishedFactors_left _ _ _
  have hr : floc p₂ = a₂ := withDistinguishedFactors_right _ _ _ hne.symm
  refine ⟨floc, f₂, hl, hr ▸ ⟨ha₂, hf₂, hm₂⟩, fun p h₁ => ?_⟩
  by_cases h₂ : p = p₂
  · subst p
    unfold divisionLocalTests
    rw [withDistinguishedFactors_right _ _ _ hne.symm]
    apply Langlands.Hecke.TestFunction.ext
    intro x
    exact congrArg (g p₂) (e₂.symm_apply_apply x)
  unfold divisionLocalTests
  rw [withDistinguishedFactors_other _ _ _ h₁ h₂]
  have heq : floc p = a p h₁ h₂ := withDistinguishedFactors_other _ _ _ h₁ h₂
  rw [heq]
  apply Langlands.Hecke.TestFunction.ext
  intro x
  exact congrArg (g p) ((matrixChart A p r (C.split p h₁ h₂)).symm_apply_apply x)

variable (B : ∀ p : P, SmoothRep.{0, 0, 0} ℂ
    (PlaceGroupPoints E
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (Sum.inr p)))
  (B₁ : SmoothRep.{0, 0, 0} ℂ Δ₁ˣ) (B₂ : SmoothRep.{0, 0, 0} ℂ Δ₂ˣ)

omit [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁] in
/-- The product of characters away from the cuspidal place has one sign from
the remaining division place. -/
theorem prod_distribution_eq_sign_away_cuspidalPlace
    (hLc : JacquetLanglandsMatchingTraceStatement.{0, 0, 0}) (hne : p₁ ≠ p₂)
    (hd₂ : Module.finrank (FiniteCompletion E p₂) Δ₂ = (r + 1) ^ 2)
    (hB : ∀ p, (B p).IsAdmissible)
    (hB' : ∀ p, (matchingLocalRepresentation C t₁ t₂ B B₁ B₂ p).IsAdmissible)
    (hr : completionJacquetLanglandsPair p₂ (r + 1) Δ₂
      (ModuleCat.of ℂ (B p₂)) (ModuleCat.of ℂ B₂)
      ((B p₂).representation.comp (matrixTraceChart (r := r) p₂).symm.toMonoidHom)
      B₂.representation)
    (Ω : Finset P) (h₁Ω : p₁ ∉ Ω) (h₂Ω : p₂ ∈ Ω)
    (floc : ∀ p : P, SchwartzBruhat (Mₚ p)) (f₁ : SchwartzBruhat Δ₁ˣ) (f₂ : SchwartzBruhat Δ₂ˣ)
    (hm₂ : IsRegularMatchingTestPair (matrixTraceHaar E r p₂) ν₂ (floc p₂) f₂) :
    (∏ p ∈ Ω, Character.distribution (localHaar E r p) (B p).representation (hB p)
      (generalLinearLocalTests floc p)) =
    (-1 : ℂ) ^ r * ∏ p ∈ Ω, Character.distribution (C.divisionTraceHaar t₁ t₂ ν₁ ν₂ p)
      (matchingLocalRepresentation C t₁ t₂ B B₁ B₂ p).representation (hB' p)
      (divisionLocalTests A C.split floc (TestFunction.pullback (placeChart A p₁ t₁).toHomeomorph f₁)
        (TestFunction.pullback (placeChart A p₂ t₂).toHomeomorph f₂) p) := by
  classical
  let R := matchingLocalRepresentation C t₁ t₂ B B₁ B₂
  let μD := C.divisionTraceHaar t₁ t₂ ν₁ ν₂
  let g₁ := TestFunction.pullback (placeChart A p₁ t₁).toHomeomorph f₁
  let g₂ := TestFunction.pullback (placeChart A p₂ t₂).toHomeomorph f₂
  let g := divisionLocalTests A C.split floc g₁ g₂
  let dG (p : P) := Character.distribution (localHaar E r p) (B p).representation (hB p)
    (generalLinearLocalTests floc p)
  let dD (p : P) := Character.distribution (μD p) (R p).representation (hB' p) (g p)
  change (∏ p ∈ Ω, dG p) = (-1 : ℂ) ^ r * ∏ p ∈ Ω, dD p
  let claims (p : P) (a : ℂ) (X : SmoothRep.{0, 0, 0} ℂ (Dₚ p)) : Prop :=
    ∀ h : X.IsAdmissible, dG p = a * Character.distribution (μD p) X.representation h (g p)
  have hright : dG p₂ = (-1 : ℂ) ^ r * dD p₂ := by
    have hc : claims p₂ ((-1 : ℂ) ^ r) (R p₂) := by
      dsimp only [R]
      rw [matchingLocalRepresentation_right C t₁ t₂ B B₁ B₂ hne]
      intro h
      dsimp only [claims]
      have hg : g p₂ = g₂ := withDistinguishedFactors_right _ _ _ hne.symm
      rw [hg]
      exact distribution_eq_sign_mul_of_matching p₂ hLc hd₂ t₂ (μD p₂) ν₂
        (C.measurePreserving_divisionTraceHaar_right t₁ t₂ ν₁ ν₂ hne)
        (B p₂) B₂ (hB p₂) h hr floc f₂ hm₂
    exact hc (hB' p₂)
  have hsplit (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) : dG p = dD p := by
    let e := splitLocalTraceChart p (C.split p h₁ h₂)
    have he : MeasurePreserving e (μD p) (localHaar E r p) := by
      dsimp only [μD]
      rw [C.divisionTraceHaar_split t₁ t₂ ν₁ ν₂ p h₁ h₂]
      exact measurePreserving_splitLocalTraceChart p _
    have htest : TestFunction.pullback e.symm.toHomeomorph (g p) = generalLinearLocalTests floc p := by
      have hg : g p = TestFunction.pullback (matrixChart A p r (C.split p h₁ h₂)).toHomeomorph
          (floc p) := withDistinguishedFactors_other _ _ _ h₁ h₂
      rw [hg]
      apply Langlands.Hecke.TestFunction.ext
      intro x
      apply congrArg (floc p)
      exact (matrixChart A p r (C.split p h₁ h₂)).apply_symm_apply (matrixTraceChart p x)
    have hc : claims p 1 (R p) := by
      dsimp only [R]
      rw [matchingLocalRepresentation_split C t₁ t₂ B B₁ B₂ h₁ h₂]
      intro h
      have hd := distribution_comp_equiv_of_measurePreserving e he (B p).representation (hB p) h (g p)
      rw [htest] at hd
      change dG p = 1 * Character.distribution (μD p)
        ((B p).representation.comp e.toMonoidHom) h (g p)
      rw [one_mul]
      exact hd.symm
    simpa only [one_mul] using hc (hB' p)
  have hrest : (∏ p ∈ Ω \ {p₂}, dG p) = ∏ p ∈ Ω \ {p₂}, dD p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hΩ, hp₂⟩ := Finset.mem_sdiff.mp hp
    exact hsplit p (fun h => h₁Ω (h ▸ hΩ)) (fun h => hp₂ (Finset.mem_singleton.mpr h))
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h₂Ω dG,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h₂Ω dD, hright, hrest, mul_assoc]

end Langlands.TraceFormula
