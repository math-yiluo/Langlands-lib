import Langlands.TraceFormula.FiniteGlobalizationTensor
import Langlands.TraceFormula.GeneralLinearBaseChangeLocal

/-! # The finite tensor formula on full adelic points of GL_n -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped BigOperators CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis

universe u

private local instance (FieldType : Type u) [Field FieldType] (rank : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin rank) (CommRingCat.of FieldType)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin rank) (CommRingCat.of FieldType)

private local instance (FieldType : Type u) [Field FieldType] (rank : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin rank) (CommRingCat.of FieldType)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin rank) (CommRingCat.of FieldType)

variable (FieldType : Type u) [Field FieldType] [NumberField FieldType] (rank : ℕ)
  (chosen : Finset (FinitePlace FieldType))

private local instance : DecidableEq (FinitePlace FieldType) := Classical.decEq _

local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin rank) (CommRingCat.of FieldType)
local notation "A" => AdelicGroupPoints FieldType GLₙ
local notation "Af" => FiniteAdelicGL FieldType rank

set_option maxRecDepth 3200 in
set_option maxHeartbeats 1600000 in
/-- The finite part of a full adelic point evaluates the Schwartz tensor by
its selected local tests times the indicator of outside integrality. -/
def GeneralLinearFiniteTensorFormulaStatement : Prop :=
  ∀ (tests : ∀ place : chosen, SchwartzBruhat (FiniteLocalGL FieldType rank place))
    (localTests : (place : FinitePlace FieldType) → PlaceGroupPoints FieldType GLₙ (.inr place) → ℂ),
    (∀ place (hPlace : place ∈ chosen) point,
      localTests place point =
        tests ⟨place, hPlace⟩ (localGLHomeomorph FieldType rank (.inr place) point)) →
    ∀ point : A,
      GlobalizationTensor.finiteSchwartzTest FieldType rank chosen tests
          (GeneralLinearGroupPoints.finiteHomeomorph FieldType rank
            (AdelicGroupPoints.finite FieldType GLₙ point)) =
        {value : A | ∀ place ∉ chosen, AdelicGroupPoints.atPlace FieldType GLₙ (.inr place) value ∈
          glIntegralSubgroup FieldType rank place}.indicator
          (fun value => ∏ place ∈ chosen,
            localTests place (AdelicGroupPoints.atPlace FieldType GLₙ (.inr place) value)) point

set_option maxRecDepth 3600 in
set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem generalLinearFiniteTensorFormula :
    GeneralLinearFiniteTensorFormulaStatement FieldType rank chosen := by
  intro tests localTests hTests point
  let finitePoint : Af := GeneralLinearGroupPoints.finiteHomeomorph FieldType rank
    (AdelicGroupPoints.finite FieldType GLₙ point)
  let outside : Set A := {value | ∀ place ∉ chosen,
    AdelicGroupPoints.atPlace FieldType GLₙ (.inr place) value ∈ glIntegralSubgroup FieldType rank place}
  have hLocal (place : FinitePlace FieldType) :
      FiniteAdelicGL.localProjection FieldType rank place finitePoint =
        localGLHomeomorph FieldType rank (.inr place)
          (AdelicGroupPoints.atPlace FieldType GLₙ (.inr place) point) := by
    dsimp only [finitePoint]
    rw [GeneralLinearGroupPoints.finiteHomeomorph_finite]
    exact GlobalizationTensor.finiteComponent_adelicHomeomorph FieldType rank place point
  have hOutside :
      GlobalizationTensor.finiteAway FieldType rank chosen finitePoint ∈
        FiniteAdelicGL.awayIntegral FieldType rank (· ∈ chosen) ↔ point ∈ outside := by
    rw [FiniteAdelicGL.mem_awayIntegral]
    constructor
    · intro h place hPlace
      have hMember := h ⟨place, hPlace⟩
      rw [GlobalizationTensor.finiteAway_apply, hLocal] at hMember
      exact hMember
    · intro h place
      rw [GlobalizationTensor.finiteAway_apply, hLocal]
      exact h place.val place.property
  change GlobalizationTensor.finiteSchwartzTest FieldType rank chosen tests finitePoint =
    outside.indicator _ point
  rw [GlobalizationTensor.finiteSchwartzTest_apply]
  have hProd :
      (∏ place : chosen, tests place (FiniteAdelicGL.localProjection FieldType rank place finitePoint)) =
        ∏ place ∈ chosen, localTests place (AdelicGroupPoints.atPlace FieldType GLₙ (.inr place) point) := by
    rw [← Finset.prod_coe_sort chosen (fun place =>
      localTests place (AdelicGroupPoints.atPlace FieldType GLₙ (.inr place) point))]
    refine Finset.prod_congr rfl fun place _ => ?_
    rw [hLocal, hTests place.val place.property]
  rw [hProd]
  by_cases hMem : point ∈ outside
  · rw [GlobalizationTensor.awayCharacteristic_of_mem _ _ _ (hOutside.mpr hMem),
      mul_one, Set.indicator_of_mem hMem]
  · have hZero : GlobalizationTensor.awayCharacteristic FieldType rank chosen
        (GlobalizationTensor.finiteAway FieldType rank chosen finitePoint) = 0 :=
      Set.indicator_of_notMem (hOutside.not.mpr hMem) _
    rw [hZero, mul_zero, Set.indicator_of_notMem hMem]

end Langlands.TraceFormula
