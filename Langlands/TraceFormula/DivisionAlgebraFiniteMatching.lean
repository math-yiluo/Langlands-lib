import Langlands.TraceFormula.DivisionAlgebraTraceHaar
import Langlands.TraceFormula.LocalCharacterSeparation
import Langlands.JacquetLanglands.DivisionRegularTransfer
import Langlands.JacquetLanglands.JacquetLanglandsMatchingTraceStatement
import Langlands.JacquetLanglands.HarrisTransfer
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # Finite-place matching tests and local character products -/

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

local instance finiteMatchingGeneralLinearIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance finiteMatchingGeneralLinearSmooth (F : Type) [Field F] (n : ℕ) :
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

local instance finiteMatchingMatrixMeasurable (p : P) : MeasurableSpace (Mₚ p) := borel _
local instance finiteMatchingMatrixBorel (p : P) : BorelSpace (Mₚ p) := ⟨rfl⟩

local instance finiteMatchingDivisionTotallyDisconnected (p : P) :
    TotallyDisconnectedSpace (Dₚ p) :=
  FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace A p

local instance finiteMatchingGeneralLinearTotallyDisconnected (p : P) :
    TotallyDisconnectedSpace (GLₚ p) :=
  Langlands.Automorphic.GeneralLinearLocalChart.totallyDisconnectedSpace E r p

/-- At a split place the two matrix charts identify the two groups of local points. -/
def splitLocalTraceChart (p : P)
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)) : Dₚ p ≃ₜ* GLₚ p :=
  (matrixChart A p r s).trans (matrixTraceChart (r := r) p).symm

theorem measurePreserving_splitLocalTraceChart (p : P)
    (s : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p]
      Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion E p)) :
    MeasurePreserving (splitLocalTraceChart p s) (FiniteAlgebraUnits.PlaceChart.localHaar A p r s)
      (localHaar E r p) := by
  let m := (matrixTraceChart (r := r) p).toMulEquiv
  let sm := (matrixChart A p r s).toMulEquiv
  have hm (y : GLₚ p) : m y = GroupScheme.GeneralLinear.affinePointsEquiv (Fin (r + 1))
      (CommRingCat.of E) (placeCompletion E (.inr p)) y :=
    GroupScheme.GeneralLinear.affinePointsHomeomorph_apply (Fin (r + 1))
      (CommRingCat.of E) (placeCompletion E (.inr p)) y
  have hc : Measurable (splitLocalTraceChart p s) := (splitLocalTraceChart p s).continuous.measurable
  let : TopologicalSpace (FiniteLocalGL E (r + 1) p) := canonicalTopology E r p
  let : MeasurableSpace (FiniteLocalGL E (r + 1) p) := borel _
  let : BorelSpace (FiniteLocalGL E (r + 1) p) := ⟨rfl⟩
  let e := localChart E r p
  have hp := (measurePreserving_localChart E r p).symm e.toHomeomorph.toMeasurableEquiv
  have h := hp.comp (measurePreserving_splitChart A p r s)
  refine h.congr hc (Filter.Eventually.of_forall ?_)
  intro x
  change e.toMulEquiv.symm ((splitChart A p r s).toMulEquiv x) = m.symm (sm x)
  apply m.injective
  rw [m.apply_symm_apply, hm]
  change e.toMulEquiv (e.toMulEquiv.symm ((splitChart A p r s).toMulEquiv x)) = sm x
  rw [MulEquiv.apply_symm_apply]
  rfl

section DivisionCharacter

variable (p : P) {Δ : Type} [DivisionRing Δ] [Algebra (FiniteCompletion E p) Δ]
  [FiniteDimensional (FiniteCompletion E p) Δ] [Algebra.IsCentral (FiniteCompletion E p) Δ]
  [TopologicalSpace Δ] [IsModuleTopology (FiniteCompletion E p) Δ] [IsTopologicalRing Δ]

local instance finiteMatchingModelMeasurable : MeasurableSpace Δˣ := borel _
local instance finiteMatchingModelBorel : BorelSpace Δˣ := ⟨rfl⟩

/-- In the two local charts, the character identity for matching tests retains its
Jacquet–Langlands sign. -/
theorem distribution_eq_sign_mul_of_matching
    (hLc : JacquetLanglandsMatchingTraceStatement.{0, 0, 0})
    (hd : Module.finrank (FiniteCompletion E p) Δ = (r + 1) ^ 2)
    (t : FiniteCompletion E p ⊗[E] A ≃ₐ[FiniteCompletion E p] Δ)
    (mu : Measure (Dₚ p)) [mu.IsHaarMeasure] (ν : Measure Δˣ) [ν.IsHaarMeasure]
    (hμ : MeasurePreserving (placeChart A p t) mu ν)
    (B : SmoothRep.{0, 0, 0} ℂ (GLₚ p)) (B' : SmoothRep.{0, 0, 0} ℂ Δˣ)
    (hB : B.IsAdmissible) (hB' : (SmoothRep.pullback (placeChart A p t) B').IsAdmissible)
    (hpair : completionJacquetLanglandsPair p (r + 1) Δ
      (ModuleCat.of ℂ B) (ModuleCat.of ℂ B')
      (B.representation.comp (matrixTraceChart (r := r) p).symm.toMonoidHom) B'.representation)
    (floc : ∀ q : P, SchwartzBruhat (Mₚ q)) (g : SchwartzBruhat Δˣ)
    (hm : IsRegularMatchingTestPair (matrixTraceHaar E r p) ν (floc p) g) :
    Character.distribution (localHaar E r p) B.representation hB (generalLinearLocalTests floc p) =
      (-1 : ℂ) ^ r * Character.distribution mu (SmoothRep.pullback (placeChart A p t) B').representation
        hB' (TestFunction.pullback (placeChart A p t).toHomeomorph g) := by
  let : ValuativeRel (FiniteCompletion E p) := (CompletionPadic.topologicalData p).valuativeRel
  let : IsNonarchimedeanLocalField (FiniteCompletion E p) :=
    (CompletionPadic.topologicalData p).localField
  let : CharZero (FiniteCompletion E p) := Algebra.charZero_of_charZero E _
  let : T2Space (Mₚ p) := generalLinear_t2Space (FiniteCompletion E p) (r + 1)
  let : LocallyCompactSpace (Mₚ p) := generalLinear_locallyCompactSpace (FiniteCompletion E p) (r + 1)
  let : TotallyDisconnectedSpace (Mₚ p) :=
    generalLinear_totallyDisconnectedSpace (FiniteCompletion E p) (r + 1)
  let : T2Space Δˣ := units_t2Space (FiniteCompletion E p) Δ
  let : LocallyCompactSpace Δˣ := units_locallyCompactSpace (FiniteCompletion E p) Δ
  let : TotallyDisconnectedSpace Δˣ := units_totallyDisconnectedSpace (FiniteCompletion E p) Δ
  let e := matrixTraceChart (r := r) p
  let e' := placeChart A p t
  have hp : IsJacquetLanglandsPair (FiniteCompletion E p) Δ (r + 1)
      (B.representation.comp e.symm.toMonoidHom) B'.representation := hpair
  have hG := distribution_comp_equiv_of_measurePreserving e.symm
    ((measurePreserving_matrixTraceHaar p).symm e.toHomeomorph.toMeasurableEquiv)
    B.representation hB hp.isAdmissible (floc p)
  have htest : TestFunction.pullback e.symm.symm.toHomeomorph (floc p) =
      generalLinearLocalTests floc p := by
    apply Langlands.Hecke.TestFunction.ext
    intro x
    rfl
  rw [htest] at hG
  have hD := distribution_comp_equiv_of_measurePreserving e' hμ
    B'.representation hp.isAdmissible_right hB' (TestFunction.pullback e'.toHomeomorph g)
  have hcancel : TestFunction.pullback e'.symm.toHomeomorph
      (TestFunction.pullback e'.toHomeomorph g) = g := by
    apply Langlands.Hecke.TestFunction.ext
    intro x
    exact congrArg g (e'.apply_symm_apply x)
  rw [hcancel] at hD
  have h := hLc (FiniteCompletion E p) Δ (r + 1) hd B B'
    (B.representation.comp e.symm.toMonoidHom) B'.representation hp
    (matrixTraceHaar E r p) ν (floc p) g hm.1 hm.2.1 hm.2.2
  calc
    _ = Character.distribution (matrixTraceHaar E r p)
        (B.representation.comp e.symm.toMonoidHom) hp.isAdmissible (floc p) := hG.symm
    _ = (-1 : ℂ) ^ r * Character.distribution ν B'.representation hp.isAdmissible_right g := by
      simpa only [Nat.add_sub_cancel] using h
    _ = _ := congrArg ((-1 : ℂ) ^ r * ·) hD.symm

end DivisionCharacter

section Division

variable {Δ₁ Δ₂ : Type} [DivisionRing Δ₁] [DivisionRing Δ₂]
  [Algebra (FiniteCompletion E p₁) Δ₁] [Algebra (FiniteCompletion E p₂) Δ₂]
  [FiniteDimensional (FiniteCompletion E p₁) Δ₁] [FiniteDimensional (FiniteCompletion E p₂) Δ₂]
  [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
  [TopologicalSpace Δ₁] [TopologicalSpace Δ₂]
  [IsModuleTopology (FiniteCompletion E p₁) Δ₁] [IsModuleTopology (FiniteCompletion E p₂) Δ₂]
  [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂]

local instance finiteMatchingLeftMeasurable : MeasurableSpace Δ₁ˣ := borel _
local instance finiteMatchingRightMeasurable : MeasurableSpace Δ₂ˣ := borel _
local instance finiteMatchingLeftBorel : BorelSpace Δ₁ˣ := ⟨rfl⟩
local instance finiteMatchingRightBorel : BorelSpace Δ₂ˣ := ⟨rfl⟩

variable (C : DivisionAlgebraTraceData A r p₁ p₂)
  (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁)
  (t₂ : FiniteCompletion E p₂ ⊗[E] A ≃ₐ[FiniteCompletion E p₂] Δ₂)
  (ν₁ : Measure Δ₁ˣ) (ν₂ : Measure Δ₂ˣ) [ν₁.IsHaarMeasure] [ν₂.IsHaarMeasure]

/-- Regular units in the two division charts and the whole group at split places. -/
def divisionTestLocus (p : P) : Set (Dₚ p) :=
  withDistinguishedFactors (B := fun q : P => Set (Dₚ q))
    ((placeChart A p₁ t₁) ⁻¹' {x | IsRegular (FiniteCompletion E p₁) Δ₁ x})
    ((placeChart A p₂ t₂) ⁻¹' {x | IsRegular (FiniteCompletion E p₂) Δ₂ x})
    (fun _ _ _ => Set.univ) p

omit [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂] in
theorem divisionTestLocus_left :
    divisionTestLocus t₁ t₂ p₁ =
      (placeChart A p₁ t₁) ⁻¹' {x | IsRegular (FiniteCompletion E p₁) Δ₁ x} :=
  withDistinguishedFactors_left _ _ _

omit [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂] in
theorem divisionTestLocus_right (hne : p₁ ≠ p₂) :
    divisionTestLocus t₁ t₂ p₂ =
      (placeChart A p₂ t₂) ⁻¹' {x | IsRegular (FiniteCompletion E p₂) Δ₂ x} :=
  withDistinguishedFactors_right _ _ _ hne.symm

omit [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂] in
theorem divisionTestLocus_split {p : P} (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) :
    divisionTestLocus t₁ t₂ p = Set.univ :=
  withDistinguishedFactors_other _ _ _ h₁ h₂

/-- A family of local tests in the indicated loci has matching matrix tests, with the
original tests recovered on the division-group local points. -/
theorem exists_matchingFiniteTests (hne : p₁ ≠ p₂)
    (hd₁ : Module.finrank (FiniteCompletion E p₁) Δ₁ = (r + 1) ^ 2)
    (hd₂ : Module.finrank (FiniteCompletion E p₂) Δ₂ = (r + 1) ^ 2)
    (g : ∀ p : P, SchwartzBruhat (Dₚ p))
    (hg₁ : Function.support (g p₁ : Dₚ p₁ → ℂ) ⊆ divisionTestLocus t₁ t₂ p₁)
    (hg₂ : Function.support (g p₂ : Dₚ p₂ → ℂ) ⊆ divisionTestLocus t₁ t₂ p₂) :
    ∃ (floc : ∀ p : P, SchwartzBruhat (Mₚ p)) (f₁ : SchwartzBruhat Δ₁ˣ) (f₂ : SchwartzBruhat Δ₂ˣ),
      IsRegularMatchingTestPair (matrixTraceHaar E r p₁) ν₁ (floc p₁) f₁ ∧
      IsRegularMatchingTestPair (matrixTraceHaar E r p₂) ν₂ (floc p₂) f₂ ∧
      divisionLocalTests A C.split floc (TestFunction.pullback (placeChart A p₁ t₁).toHomeomorph f₁)
        (TestFunction.pullback (placeChart A p₂ t₂).toHomeomorph f₂) = g := by
  let e₁ := placeChart A p₁ t₁
  let e₂ := placeChart A p₂ t₂
  let f₁ := TestFunction.pullback e₁.symm.toHomeomorph (g p₁)
  let f₂ := TestFunction.pullback e₂.symm.toHomeomorph (g p₂)
  have hf₁ : IsDivisionRegularSupported (FiniteCompletion E p₁) Δ₁ (f₁ : Δ₁ˣ → ℂ) := by
    intro x hx
    have h := hg₁ (show e₁.symm x ∈ Function.support (g p₁ : Dₚ p₁ → ℂ) from hx)
    rw [divisionTestLocus_left] at h
    change IsRegular (FiniteCompletion E p₁) Δ₁ (e₁ (e₁.symm x)) at h
    simpa only [e₁.apply_symm_apply] using h
  have hf₂ : IsDivisionRegularSupported (FiniteCompletion E p₂) Δ₂ (f₂ : Δ₂ˣ → ℂ) := by
    intro x hx
    have h := hg₂ (show e₂.symm x ∈ Function.support (g p₂ : Dₚ p₂ → ℂ) from hx)
    rw [divisionTestLocus_right t₁ t₂ hne] at h
    change IsRegular (FiniteCompletion E p₂) Δ₂ (e₂ (e₂.symm x)) at h
    simpa only [e₂.apply_symm_apply] using h
  let : ValuativeRel (FiniteCompletion E p₁) := (CompletionPadic.topologicalData p₁).valuativeRel
  let : IsNonarchimedeanLocalField (FiniteCompletion E p₁) :=
    (CompletionPadic.topologicalData p₁).localField
  let : ValuativeRel (FiniteCompletion E p₂) := (CompletionPadic.topologicalData p₂).valuativeRel
  let : IsNonarchimedeanLocalField (FiniteCompletion E p₂) :=
    (CompletionPadic.topologicalData p₂).localField
  let : CharZero (FiniteCompletion E p₁) := Algebra.charZero_of_charZero E _
  let : CharZero (FiniteCompletion E p₂) := Algebra.charZero_of_charZero E _
  obtain ⟨a₁, ha₁, hm₁⟩ := divisionRegularTransfer (FiniteCompletion E p₁) Δ₁ (r + 1) hd₁
    (matrixTraceHaar E r p₁) ν₁ f₁ hf₁
  obtain ⟨a₂, ha₂, hm₂⟩ := divisionRegularTransfer (FiniteCompletion E p₂) Δ₂ (r + 1) hd₂
    (matrixTraceHaar E r p₂) ν₂ f₂ hf₂
  let a (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) : SchwartzBruhat (Mₚ p) :=
    TestFunction.pullback (matrixChart A p r (C.split p h₁ h₂)).symm.toHomeomorph (g p)
  let floc := withDistinguishedFactors (B := fun p : P => SchwartzBruhat (Mₚ p))
    (i := p₁) (j := p₂) a₁ a₂ a
  have hl : floc p₁ = a₁ := withDistinguishedFactors_left _ _ _
  have hr : floc p₂ = a₂ := withDistinguishedFactors_right _ _ _ hne.symm
  refine ⟨floc, f₁, f₂, hl ▸ ⟨ha₁, hf₁, hm₁⟩, hr ▸ ⟨ha₂, hf₂, hm₂⟩, ?_⟩
  funext p
  by_cases h₁ : p = p₁
  · subst p
    unfold divisionLocalTests
    rw [withDistinguishedFactors_left]
    apply Langlands.Hecke.TestFunction.ext
    intro x
    exact congrArg (g p₁) (e₁.symm_apply_apply x)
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

/-- Pull back the split one-place factors and the two Jacquet–Langlands partners to
the actual local points. -/
def matchingLocalRepresentation (p : P) : SmoothRep.{0, 0, 0} ℂ (Dₚ p) :=
  withDistinguishedFactors (B := fun q : P => SmoothRep.{0, 0, 0} ℂ (Dₚ q)) (i := p₁) (j := p₂)
    (SmoothRep.pullback (placeChart A p₁ t₁) B₁) (SmoothRep.pullback (placeChart A p₂ t₂) B₂)
    (fun q h₁ h₂ => SmoothRep.pullback (splitLocalTraceChart q (C.split q h₁ h₂)) (B q)) p

omit [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
  [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂] in
theorem matchingLocalRepresentation_left :
    matchingLocalRepresentation C t₁ t₂ B B₁ B₂ p₁ = SmoothRep.pullback (placeChart A p₁ t₁) B₁ :=
  withDistinguishedFactors_left _ _ _

omit [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
  [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂] in
theorem matchingLocalRepresentation_right (hne : p₁ ≠ p₂) :
    matchingLocalRepresentation C t₁ t₂ B B₁ B₂ p₂ = SmoothRep.pullback (placeChart A p₂ t₂) B₂ :=
  withDistinguishedFactors_right _ _ _ hne.symm

omit [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
  [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂] in
theorem matchingLocalRepresentation_split {p : P} (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) :
    matchingLocalRepresentation C t₁ t₂ B B₁ B₂ p =
      SmoothRep.pullback (splitLocalTraceChart p (C.split p h₁ h₂)) (B p) :=
  withDistinguishedFactors_other _ _ _ h₁ h₂

omit [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
  [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂] in
theorem matchingLocalRepresentation_isAdmissible (hne : p₁ ≠ p₂)
    (hB : ∀ p, (B p).IsAdmissible) (hB₁ : B₁.IsAdmissible) (hB₂ : B₂.IsAdmissible) (p : P) :
    (matchingLocalRepresentation C t₁ t₂ B B₁ B₂ p).IsAdmissible := by
  by_cases h₁ : p = p₁
  · subst p
    rw [matchingLocalRepresentation_left C t₁ t₂ B B₁ B₂]
    exact isAdmissible_comp_continuousMulEquiv _ _ hB₁
  by_cases h₂ : p = p₂
  · subst p
    rw [matchingLocalRepresentation_right C t₁ t₂ B B₁ B₂ hne]
    exact isAdmissible_comp_continuousMulEquiv _ _ hB₂
  rw [matchingLocalRepresentation_split C t₁ t₂ B B₁ B₂ h₁ h₂]
  exact isAdmissible_comp_continuousMulEquiv _ _ (hB p)

omit [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion E p₂) Δ₂]
  [IsTopologicalRing Δ₁] [IsTopologicalRing Δ₂] in
theorem matchingLocalRepresentation_isIrreducible (hne : p₁ ≠ p₂)
    (hB : ∀ p, (B p).IsIrreducible) (hB₁ : B₁.IsIrreducible) (hB₂ : B₂.IsIrreducible) (p : P) :
    (matchingLocalRepresentation C t₁ t₂ B B₁ B₂ p).IsIrreducible := by
  by_cases h₁ : p = p₁
  · subst p
    rw [matchingLocalRepresentation_left C t₁ t₂ B B₁ B₂]
    exact (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hB₁
  by_cases h₂ : p = p₂
  · subst p
    rw [matchingLocalRepresentation_right C t₁ t₂ B B₁ B₂ hne]
    exact (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr hB₂
  rw [matchingLocalRepresentation_split C t₁ t₂ B B₁ B₂ h₁ h₂]
  exact (isIrreducible_comp_continuousMulEquiv_iff _ _).mpr (hB p)

/-- The product of finite characters agrees on matching tests. Each division-place
identity contributes the same sign, and the two signs cancel. -/
theorem prod_distribution_eq_of_matchingTests
    (hLc : JacquetLanglandsMatchingTraceStatement.{0, 0, 0}) (hne : p₁ ≠ p₂)
    (hd₁ : Module.finrank (FiniteCompletion E p₁) Δ₁ = (r + 1) ^ 2)
    (hd₂ : Module.finrank (FiniteCompletion E p₂) Δ₂ = (r + 1) ^ 2)
    (hB : ∀ p, (B p).IsAdmissible)
    (hB' : ∀ p, (matchingLocalRepresentation C t₁ t₂ B B₁ B₂ p).IsAdmissible)
    (hl : completionJacquetLanglandsPair p₁ (r + 1) Δ₁
      (ModuleCat.of ℂ (B p₁)) (ModuleCat.of ℂ B₁)
      ((B p₁).representation.comp (matrixTraceChart (r := r) p₁).symm.toMonoidHom)
      B₁.representation)
    (hr : completionJacquetLanglandsPair p₂ (r + 1) Δ₂
      (ModuleCat.of ℂ (B p₂)) (ModuleCat.of ℂ B₂)
      ((B p₂).representation.comp (matrixTraceChart (r := r) p₂).symm.toMonoidHom)
      B₂.representation)
    (Ω : Finset P) (h₁Ω : p₁ ∈ Ω) (h₂Ω : p₂ ∈ Ω)
    (floc : ∀ p : P, SchwartzBruhat (Mₚ p)) (f₁ : SchwartzBruhat Δ₁ˣ) (f₂ : SchwartzBruhat Δ₂ˣ)
    (hm₁ : IsRegularMatchingTestPair (matrixTraceHaar E r p₁) ν₁ (floc p₁) f₁)
    (hm₂ : IsRegularMatchingTestPair (matrixTraceHaar E r p₂) ν₂ (floc p₂) f₂) :
    (∏ p ∈ Ω, Character.distribution (localHaar E r p) (B p).representation (hB p)
      (generalLinearLocalTests floc p)) =
    ∏ p ∈ Ω, Character.distribution (C.divisionTraceHaar t₁ t₂ ν₁ ν₂ p)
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
  change (∏ p ∈ Ω, dG p) = ∏ p ∈ Ω, dD p
  let claims (p : P) (a : ℂ) (X : SmoothRep.{0, 0, 0} ℂ (Dₚ p)) : Prop :=
    ∀ h : X.IsAdmissible, dG p = a * Character.distribution (μD p) X.representation h (g p)
  have hleft : dG p₁ = (-1 : ℂ) ^ r * dD p₁ := by
    have hc : claims p₁ ((-1 : ℂ) ^ r) (R p₁) := by
      dsimp only [R]
      rw [matchingLocalRepresentation_left]
      intro h
      dsimp only [claims]
      have hg : g p₁ = g₁ := withDistinguishedFactors_left _ _ _
      rw [hg]
      exact distribution_eq_sign_mul_of_matching p₁ hLc hd₁ t₁ (μD p₁) ν₁
        (C.measurePreserving_divisionTraceHaar_left t₁ t₂ ν₁ ν₂)
        (B p₁) B₁ (hB p₁) h hl floc f₁ hm₁
    exact hc (hB' p₁)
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
  have hmem : p₂ ∈ Ω \ {p₁} :=
    Finset.mem_sdiff.mpr ⟨h₂Ω, fun hp => hne.symm (Finset.mem_singleton.mp hp)⟩
  have hrest : (∏ p ∈ (Ω \ {p₁}) \ {p₂}, dG p) = ∏ p ∈ (Ω \ {p₁}) \ {p₂}, dD p := by
    apply Finset.prod_congr rfl
    intro p hp
    have h₁ := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).2
    have h₂ := (Finset.mem_sdiff.mp hp).2
    exact hsplit p (fun h => h₁ (Finset.mem_singleton.mpr h)) (fun h => h₂ (Finset.mem_singleton.mpr h))
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h₁Ω dG,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem h₁Ω dD,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hmem dG,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hmem dD, hrest]
  rw [hleft, hright]
  have hsign : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  calc
    _ = ((-1 : ℂ) ^ r * (-1 : ℂ) ^ r) *
        (dD p₁ * (dD p₂ * ∏ p ∈ (Ω \ {p₁}) \ {p₂}, dD p)) := by ac_rfl
    _ = _ := by rw [hsign, one_mul]

end Division

end Langlands.TraceFormula
