import Langlands.TraceFormula.AdelicFinitePlaceExterior
import Mathlib.Basic.Complex.BigOperators

/-! # Positivity of the exterior factor of a restricted adelic tensor -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped BigOperators CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global AdelicGroupPoints Langlands.GroupScheme

universe u

variable (FieldType : Type u) [Field FieldType] [NumberField FieldType]
  (group : GroupScheme (Spec (CommRingCat.of FieldType)))
  (place : FinitePlace FieldType) (chosen : Finset (Place FieldType))
  (levels : (index : Place FieldType) → Subgroup (PlaceGroupPoints FieldType group index))
  (tests : (index : Place FieldType) → PlaceGroupPoints FieldType group index → ℂ)

private local instance : DecidableEq (Place FieldType) := Classical.decEq _

local notation "A" => AdelicGroupPoints FieldType group

/-- Nonnegative real local factors give a nonnegative exterior factor. It is
strictly positive at an adelic point when all the retained local factors are
positive there and every outside coordinate belongs to its level subgroup. -/
def FinitePlaceExteriorPositivityStatement : Prop :=
  (∀ index ∈ chosen.erase (.inr place), ∀ point,
    0 ≤ (tests index point).re ∧ (tests index point).im = 0) →
  let exterior := finitePlaceExteriorFactor FieldType group place chosen levels tests
  (∀ point, 0 ≤ (exterior point).re ∧ (exterior point).im = 0) ∧
  ∀ point : A,
    (∀ index ∉ chosen, atPlace FieldType group index point ∈ levels index) →
    (∀ index ∈ chosen.erase (.inr place),
      0 < (tests index (atPlace FieldType group index point)).re) →
    0 < (exterior point).re

theorem finitePlaceExteriorPositivity :
    FinitePlaceExteriorPositivityStatement FieldType group place chosen levels tests := by
  intro hSign exterior
  let allowed : Set A :=
    {point | ∀ index ∉ chosen, atPlace FieldType group index point ∈ levels index}
  let exteriorReal (point : A) : ℝ :=
    ∏ index ∈ chosen.erase (.inr place), (tests index (atPlace FieldType group index point)).re
  have hProduct (point : A) :
      (∏ index ∈ chosen.erase (.inr place), tests index (atPlace FieldType group index point)) =
        (exteriorReal point : ℂ) := by
    rw [show (exteriorReal point : ℂ) = ∏ index ∈ chosen.erase (.inr place),
        ((tests index (atPlace FieldType group index point)).re : ℂ) from
      map_prod Complex.ofRealHom _ _]
    refine Finset.prod_congr rfl fun index hIndex => ?_
    exact Complex.ext rfl (hSign index hIndex _).2
  have hApply (point : A) :
      exterior point = Complex.ofReal (allowed.indicator exteriorReal point) := by
    change allowed.indicator (fun point =>
        ∏ index ∈ chosen.erase (.inr place), tests index (atPlace FieldType group index point)) point = _
    by_cases hMem : point ∈ allowed
    · rw [Set.indicator_of_mem hMem, Set.indicator_of_mem hMem, hProduct]
    · rw [Set.indicator_of_notMem hMem, Set.indicator_of_notMem hMem, Complex.ofReal_zero]
  refine ⟨fun point => ?_, fun point hAllowed hPositive => ?_⟩
  · rw [hApply, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨Set.indicator_nonneg
      (fun value _ => Finset.prod_nonneg fun index hIndex => (hSign index hIndex _).1) point, rfl⟩
  · rw [hApply, Complex.ofReal_re, Set.indicator_of_mem (show point ∈ allowed from hAllowed)]
    exact Finset.prod_pos hPositive

end Langlands.TraceFormula
