import Langlands.TraceFormula.DivisionAlgebraAwayCharts

/-!
# Split charts whose only exceptional places are the two division places

From split charts and compatible integral levels for a central simple algebra away from two
finite places `p₁`, `p₂`, this module builds charts with the same algebra isomorphisms whose
levels at every finite place other than `p₁` and `p₂` are the preimages of the integral
subgroups `GL_n(O_p)` under the split charts. Their exceptional set is `{p₁, p₂}`.
-/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped CategoryTheory.MonObj TensorProduct Classical

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GeneralLinearGroup

variable {F : Type} [Field F] [NumberField F]
  {A : Type} [Ring A] [Algebra F A] [FiniteDimensional F A] {n : ℕ}
  {p₁ p₂ : Langlands.Global.FinitePlace F}

local notation "P" => Langlands.Global.FinitePlace F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

local instance twoPlaceMatrixIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

namespace DivisionAlgebraAwayCharts

variable (C : DivisionAlgebraAwayCharts A n p₁ p₂)

/-- The levels of `C` at the archimedean places and at `p₁`, `p₂`, and the preimages of the
integral subgroups under the split charts at every other finite place. -/
def integralLevels : ∀ i : Place F, Subgroup (PlaceGroupPoints F D i)
  | .inl w => C.levels (.inl w)
  | .inr p =>
    if h₁ : p ≠ p₁ then
      if h₂ : p ≠ p₂ then
        (integralSubgroup (Fin n) (p.adicCompletionIntegers F).toSubring).comap
          ((finiteAlgebraPlaceUnitEquiv F A p).trans
            (Units.mapEquiv (C.finite p h₁ h₂).toRingEquiv.toMulEquiv)).toMonoidHom
      else C.levels (.inr p)
    else C.levels (.inr p)

theorem integralLevels_finite (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) :
    C.integralLevels (.inr p) =
      (integralSubgroup (Fin n) (p.adicCompletionIntegers F).toSubring).comap
        ((finiteAlgebraPlaceUnitEquiv F A p).trans
          (Units.mapEquiv (C.finite p h₁ h₂).toRingEquiv.toMulEquiv)).toMonoidHom := by
  simp only [integralLevels, dite_eq_left h₁, dite_eq_left h₂]

theorem integralLevels_left : C.integralLevels (.inr p₁) = C.levels (.inr p₁) := by
  simp [integralLevels]

theorem integralLevels_right : C.integralLevels (.inr p₂) = C.levels (.inr p₂) := by
  by_cases h : p₂ = p₁
  · subst h
    simp [integralLevels]
  · simp only [integralLevels, ne_eq, h, not_false_eq_true, dite_true, not_true_eq_false,
      dite_false]

/-- Away from `p₁` and `p₂` the split chart identifies the new levels with the integral
subgroups. -/
theorem mem_integralLevels_iff (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂)
    (x : PlaceGroupPoints F D (.inr p)) :
    x ∈ C.integralLevels (.inr p) ↔
      finiteSplitPointEquiv A n p (C.finite p h₁ h₂) x ∈ glIntegralSubgroup F n p := by
  rw [C.integralLevels_finite p h₁ h₂]
  let L := integralSubgroup (Fin n) (p.adicCompletionIntegers F).toSubring
  change Units.mapEquiv (C.finite p h₁ h₂).toRingEquiv.toMulEquiv
      (finiteAlgebraPlaceUnitEquiv F A p x) ∈ L ↔
    localGLEquiv F n (.inr p) (finiteSplitPointEquiv A n p (C.finite p h₁ h₂) x) ∈ L
  exact Iff.of_eq (congrArg (· ∈ L)
    (localGLEquiv_finiteSplitPointEquiv A n p (C.finite p h₁ h₂) x)).symm

/-- The new levels agree with those of `C` outside the exceptional set of `C`. -/
theorem integralLevels_eventuallyEq :
    ∀ᶠ i in cofinite, C.integralLevels i = C.levels i := by
  have hfin : (Sum.inr '' (C.exceptional : Set P) : Set (Place F)).Finite :=
    C.exceptional.finite_toSet.image _
  filter_upwards [hfin.eventually_cofinite_notMem] with i hi
  cases i with
  | inl w => rfl
  | inr p =>
    have hpe : p ∉ C.exceptional := fun h => hi ⟨p, h, rfl⟩
    have h₁ : p ≠ p₁ := fun h => hpe (h ▸ C.left_mem)
    have h₂ : p ≠ p₂ := fun h => hpe (h ▸ C.right_mem)
    rw [C.integralLevels_finite p h₁ h₂, C.level_eq p h₁ h₂ hpe]

/-- Split charts with the same algebra isomorphisms as `C` and exceptional set `{p₁, p₂}`:
the levels at the finite places other than `p₁`, `p₂` are the preimages of the integral
subgroups under the split charts. -/
def twoPlace : DivisionAlgebraAwayCharts A n p₁ p₂ where
  exceptional := {p₁, p₂}
  left_mem := Finset.mem_insert_self _ _
  right_mem := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  finite := C.finite
  infinite := C.infinite
  levels := C.integralLevels
  integral := C.integral.of_eventuallyEq C.integralLevels_eventuallyEq
  eventually_mem x := by
    filter_upwards [C.eventually_mem x, C.exceptional.eventually_cofinite_notMem] with p hp hpe
    have h₁ : p ≠ p₁ := fun h => hpe (h ▸ C.left_mem)
    have h₂ : p ≠ p₂ := fun h => hpe (h ▸ C.right_mem)
    rw [C.integralLevels_finite p h₁ h₂, ← C.level_eq p h₁ h₂ hpe]
    exact hp
  open_compact p := by
    by_cases h₁ : p = p₁
    · subst h₁
      rw [C.integralLevels_left]
      exact C.open_compact p
    by_cases h₂ : p = p₂
    · subst h₂
      rw [C.integralLevels_right]
      exact C.open_compact p
    let e := finiteSplitPointEquiv A n p (C.finite p h₁ h₂)
    have hset : (C.integralLevels (.inr p) : Set (PlaceGroupPoints F D (.inr p))) =
        e ⁻¹' (glIntegralSubgroup F n p : Set (PlaceGroupPoints F G (.inr p))) :=
      Set.ext fun x => C.mem_integralLevels_iff p h₁ h₂ x
    rw [hset]
    exact ⟨(isOpen_glIntegralSubgroup F n p).preimage e.continuous,
      e.toHomeomorph.isCompact_preimage.mpr (isCompact_glIntegralSubgroup F n p)⟩
  level_eq p h₁ h₂ _ := C.integralLevels_finite p h₁ h₂

@[simp] theorem twoPlace_exceptional : C.twoPlace.exceptional = {p₁, p₂} := rfl

@[simp] theorem twoPlace_finite : C.twoPlace.finite = C.finite := rfl

@[simp] theorem twoPlace_infinite : C.twoPlace.infinite = C.infinite := rfl

@[simp] theorem twoPlace_levels : C.twoPlace.levels = C.integralLevels := rfl

end DivisionAlgebraAwayCharts

end Langlands.TraceFormula
