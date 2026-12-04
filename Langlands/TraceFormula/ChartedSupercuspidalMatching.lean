import Langlands.TraceFormula.DivisionAlgebraCuspidalMatchingTrace
import Langlands.TraceFormula.DivisionAlgebraTraceHaar
import Langlands.TraceFormula.LocalCharacterSeparation
import Langlands.JacquetLanglands.SupercuspidalMatchingSelection
import Langlands.JacquetLanglands.HarrisTransfer
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # Choosing the cuspidal matching factor in the completion charts -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 2400000

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GeneralLinearLocalChart
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Hecke Langlands.JacquetLanglands
open FiniteAlgebraUnits.PlaceChart (placeChart)

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {r : ℕ} (p : Langlands.Global.FinitePlace E)

local instance chartedMatchingGeneralLinearIsAffine :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin (r + 1)) (CommRingCat.of E)

local instance chartedMatchingGeneralLinearSmooth :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin (r + 1)) (CommRingCat.of E)

set_option hygiene false in
local notation "K" => FiniteCompletion E p
set_option hygiene false in
local notation "Dₚ" => PlaceGroupPoints E (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)) (Sum.inr p)
set_option hygiene false in
local notation "GLₚ" => PlaceGroupPoints E
  (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)) (Sum.inr p)
set_option hygiene false in
local notation "M" => Langlands.GeneralLinear (r + 1) K

local instance chartedMatchingValuativeRel : ValuativeRel K := (CompletionPadic.topologicalData p).valuativeRel
local instance chartedMatchingLocalField : IsNonarchimedeanLocalField K := (CompletionPadic.topologicalData p).localField
local instance chartedMatchingCharZero : CharZero K := Algebra.charZero_of_charZero E K
local instance chartedMatchingT2 : T2Space M := JacquetLanglands.generalLinear_t2Space K (r + 1)
local instance chartedMatchingLocallyCompact : LocallyCompactSpace M := JacquetLanglands.generalLinear_locallyCompactSpace K (r + 1)
local instance chartedMatchingTotallyDisconnected : TotallyDisconnectedSpace M := JacquetLanglands.generalLinear_totallyDisconnectedSpace K (r + 1)
local instance chartedMatchingMeasurable : MeasurableSpace M := borel _
local instance chartedMatchingBorel : BorelSpace M := ⟨rfl⟩
local instance chartedMatchingDivisionTotallyDisconnected :
    TotallyDisconnectedSpace Dₚ := FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace A p
local instance chartedMatchingPlaceTotallyDisconnected :
    TotallyDisconnectedSpace GLₚ := Langlands.Automorphic.GeneralLinearLocalChart.totallyDisconnectedSpace E r p

variable {Δ : Type} [DivisionRing Δ] [Algebra K Δ] [FiniteDimensional K Δ] [Algebra.IsCentral K Δ]
  [TopologicalSpace Δ] [IsModuleTopology K Δ] [IsTopologicalRing Δ]

local instance chartedMatchingUnitsMeasurable : MeasurableSpace Δˣ := borel _
local instance chartedMatchingUnitsBorel : BorelSpace Δˣ := ⟨rfl⟩

set_option hygiene false in
local notation "eG" => matrixTraceChart (r := r) p
set_option hygiene false in
local notation "eD" => placeChart A p t

/-- The finite-family selector transports to the actual local groups and their
Haar measures through the two completion charts. -/
theorem exists_chartedSupercuspidalMatchingSelection
    (hLM : SupercuspidalCoefficientDivisionMatchingStatement.{0, 0, 0})
    (t : K ⊗[E] A ≃ₐ[K] Δ) (mu : Measure Dₚ) [mu.IsHaarMeasure]
    (ν : Measure Δˣ) [ν.IsHaarMeasure] (hμ : MeasurePreserving eD mu ν)
    (B : SmoothRep.{0, 0, 0} ℂ GLₚ) (hB : B.IsAdmissible)
    (B' : SmoothRep.{0, 0, 0} ℂ Δˣ)
    (hpair : completionJacquetLanglandsPair p (r + 1) Δ (ModuleCat.of ℂ B) (ModuleCat.of ℂ B')
      (B.representation.comp (eG).symm.toMonoidHom) B'.representation)
    (hsq : IsSquareIntegrable (B.representation.comp (eG).symm.toMonoidHom))
    (hsc : GeneralLinear.IsSupercuspidal (B.representation.comp (eG).symm.toMonoidHom))
    {I : Type} [Finite I] (R : I → SmoothRep.{0, 0, 0} ℂ Dₚ)
    (hR : ∀ i, (R i).IsAdmissible) (hRi : ∀ i, (R i).IsIrreducible) :
    ∃ (f : SchwartzBruhat M) (g : SchwartzBruhat Δˣ),
      IsCuspidalMatchingTestPair (matrixTraceHaar E r p) ν f g ∧
      Character.distribution (localHaar E r p) B.representation hB
        (TestFunction.pullback (eG).toHomeomorph f) ≠ 0 ∧
      ∀ i, Character.distribution mu (R i).representation (hR i)
          (TestFunction.pullback (eD).toHomeomorph g) ≠ 0 →
        Nonempty ((R i).representation.Equiv (SmoothRep.pullback eD B').representation) := by
  let : T2Space Δˣ := units_t2Space K Δ
  let : LocallyCompactSpace Δˣ := units_locallyCompactSpace K Δ
  let : TotallyDisconnectedSpace Δˣ := units_totallyDisconnectedSpace K Δ
  let ρ (i : I) := SmoothRep.pullback (eD).symm (R i)
  have hρ (i : I) : (ρ i).IsAdmissible :=
    (isAdmissible_comp_continuousMulEquiv_iff (R i).representation (eD).symm).mpr (hR i)
  have hρi (i : I) : (ρ i).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff (R i).representation (eD).symm).mpr (hRi i)
  have hp : IsJacquetLanglandsPair K Δ (r + 1) (B.representation.comp (eG).symm.toMonoidHom)
      B'.representation := hpair
  obtain ⟨f, g, hc, hm, htr, hsel⟩ := exists_supercuspidalMatchingSelection (Nat.succ_pos r)
    (matrixTraceHaar E r p) ν (B.representation.comp (eG).symm.toMonoidHom) B'.representation
    hLM ρ hρ hρi hp hsq hsc
  have hG := distribution_comp_equiv_of_measurePreserving (eG).symm
    ((measurePreserving_matrixTraceHaar p).symm (eG).toHomeomorph.toMeasurableEquiv)
    B.representation hB hp.isAdmissible f
  refine ⟨f, g, ⟨hc, hm⟩, hG ▸ htr, ?_⟩
  intro i hi
  have hD := distribution_comp_equiv_of_measurePreserving (eD).symm
    (hμ.symm (eD).toHomeomorph.toMeasurableEquiv) (R i).representation (hR i) (hρ i) g
  obtain ⟨e⟩ := hsel i (hD.symm ▸ hi)
  have hr : (ρ i).representation.comp (eD).toMonoidHom = (R i).representation := by
    ext a v
    change (R i).representation ((eD).symm (eD a)) v = _
    rw [(eD).symm_apply_apply]
    rfl
  exact hr ▸ ⟨SmoothRep.pullbackEquiv eD e⟩

end Langlands.TraceFormula
