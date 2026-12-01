import Langlands.TraceFormula.AwayTwoFinitePlaceComparison
import Langlands.TraceFormula.DivisionAlgebraIntegralSplitLevels
import Langlands.TraceFormula.RationalDivisionParameters
import Langlands.TraceFormula.GlobalizationTensor

/-! # The common adelic group outside the division places -/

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
  (A : Type) [Ring A] [Algebra F A] [FiniteDimensional F A] (n : ℕ)

local notation "P" => Langlands.Global.FinitePlace F
local notation "K" => FiniteCompletion F
local notation "R" => InfiniteAdeleRing F
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

local instance awayMatrixIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance awayMatrixFiniteType : LocallyOfFiniteType (G).X.hom :=
  have := GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
  inferInstance

private instance finiteMatrixModuleTopology (p : P) :
    IsModuleTopology (K p) (Matrix (Fin n) (Fin n) (K p)) :=
  inferInstanceAs (IsModuleTopology (K p) (Fin n → Fin n → K p))

/-- The common finite local points in a split algebra chart. -/
def finiteSplitPointEquiv (p : P)
    (s : K p ⊗[F] A ≃ₐ[K p] Matrix (Fin n) (Fin n) (K p)) :
    PlaceGroupPoints F D (.inr p) ≃ₜ* PlaceGroupPoints F G (.inr p) :=
  (FiniteAlgebraUnits.PlaceChart.placeChart A p s).trans (localGLHomeomorph F n (.inr p)).symm

theorem localGLEquiv_finiteSplitPointEquiv (p : P)
    (s : K p ⊗[F] A ≃ₐ[K p] Matrix (Fin n) (Fin n) (K p))
    (x : PlaceGroupPoints F D (.inr p)) :
    localGLEquiv F n (.inr p) (finiteSplitPointEquiv A n p s x) =
      Units.mapEquiv s.toRingEquiv.toMulEquiv (finiteAlgebraPlaceUnitEquiv F A p x) :=
  (localGLHomeomorph F n (.inr p)).apply_symm_apply _

/-- The common local points at an archimedean place in the specialization
of the infinite adelic chart. -/
def infiniteSplitPointEquiv
    (sInf : R ⊗[F] A ≃ₐ[R] Matrix (Fin n) (Fin n) R) (w : NumberField.InfinitePlace F) :
    PlaceGroupPoints F D (.inl w) ≃ₜ* PlaceGroupPoints F G (.inl w) := by
  letI : SecondCountableTopology w.Completion := infiniteCompletion_secondCountableTopology F w
  letI : IsModuleTopology w.Completion (Matrix (Fin n) (Fin n) w.Completion) :=
    inferInstanceAs (IsModuleTopology w.Completion (Fin n → Fin n → w.Completion))
  exact (FiniteAlgebraUnits.pointChartHomeomorph (Module.finBasis F A) w.Completion
    (infiniteCompletionMatrixChart sInf w)).trans (localGLHomeomorph F n (.inl w)).symm

/-- Chosen split charts and compatible integral levels in the adelic groups. -/
structure DivisionAlgebraAwayCharts (p₁ p₂ : Langlands.Global.FinitePlace F) where
  exceptional : Finset P
  left_mem : p₁ ∈ exceptional
  right_mem : p₂ ∈ exceptional
  finite : ∀ p : P, p ≠ p₁ → p ≠ p₂ → (K p ⊗[F] A ≃ₐ[K p] Matrix (Fin n) (Fin n) (K p))
  infinite : R ⊗[F] A ≃ₐ[R] Matrix (Fin n) (Fin n) R
  levels : ∀ i : Place F, Subgroup (PlaceGroupPoints F D i)
  integral : IsUniformlyIntegral F D levels
  eventually_mem (x : AdelicGroupPoints F D) :
    ∀ᶠ p : P in cofinite, atPlace F D (.inr p) x ∈ levels (.inr p)
  open_compact (p : P) : IsOpen (levels (.inr p) : Set (PlaceGroupPoints F D (.inr p))) ∧
    IsCompact (levels (.inr p) : Set (PlaceGroupPoints F D (.inr p)))
  level_eq (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) (hp : p ∉ exceptional) :
    levels (.inr p) = (integralSubgroup (Fin n) (p.adicCompletionIntegers F).toSubring).comap
      ((finiteAlgebraPlaceUnitEquiv F A p).trans
        (Units.mapEquiv (finite p h₁ h₂).toRingEquiv.toMulEquiv)).toMonoidHom

variable (p₁ p₂ : Langlands.Global.FinitePlace F)

theorem nonempty_divisionAlgebraAwayCharts [IsSimpleRing A]
    (s : ∀ p : P, p ≠ p₁ → p ≠ p₂ →
      Nonempty (K p ⊗[F] A ≃ₐ[K p] Matrix (Fin n) (Fin n) (K p)))
    (sInf : Nonempty (R ⊗[F] A ≃ₐ[R] Matrix (Fin n) (Fin n) R)) :
    Nonempty (DivisionAlgebraAwayCharts A n p₁ p₂) := by
  obtain ⟨S, split, U, h₁, h₂, hint, hmem, hlevel, hs⟩ :=
    exists_compatibleSplitLevels (A := A) s
  exact ⟨⟨S, h₁, h₂, split, sInf.some, U, hint, hmem, hlevel, hs⟩⟩

namespace DivisionAlgebraAwayCharts

variable {A n p₁ p₂}
variable (C : DivisionAlgebraAwayCharts A n p₁ p₂)

private def toMatrixLocal :
    (i : Place F) → PlaceGroupPoints F D i →ₜ* PlaceGroupPoints F G i
  | .inl w => ContinuousMonoidHom.toContinuousMonoidHom (infiniteSplitPointEquiv A n C.infinite w)
  | .inr p =>
    if h₁ : p ≠ p₁ then
      if h₂ : p ≠ p₂ then ContinuousMonoidHom.toContinuousMonoidHom
        (finiteSplitPointEquiv A n p (C.finite p h₁ h₂))
      else 1
    else 1

private def fromMatrixLocal :
    (i : Place F) → PlaceGroupPoints F G i →ₜ* PlaceGroupPoints F D i
  | .inl w => ContinuousMonoidHom.toContinuousMonoidHom (infiniteSplitPointEquiv A n C.infinite w).symm
  | .inr p =>
    if h₁ : p ≠ p₁ then
      if h₂ : p ≠ p₂ then ContinuousMonoidHom.toContinuousMonoidHom
        (finiteSplitPointEquiv A n p (C.finite p h₁ h₂)).symm
      else 1
    else 1

private theorem toMatrixLocal_finite (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) :
    C.toMatrixLocal (.inr p) = ContinuousMonoidHom.toContinuousMonoidHom
      (finiteSplitPointEquiv A n p (C.finite p h₁ h₂)) := by
  simp only [toMatrixLocal, dite_eq_left h₁, dite_eq_left h₂]

private theorem fromMatrixLocal_finite (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂) :
    C.fromMatrixLocal (.inr p) = ContinuousMonoidHom.toContinuousMonoidHom
      (finiteSplitPointEquiv A n p (C.finite p h₁ h₂)).symm := by
  simp only [fromMatrixLocal, dite_eq_left h₁, dite_eq_left h₂]

private theorem ne_left {p : P} (hp : p ∉ C.exceptional) : p ≠ p₁ :=
  fun h => hp (h.symm ▸ C.left_mem)

private theorem ne_right {p : P} (hp : p ∉ C.exceptional) : p ≠ p₂ :=
  fun h => hp (h.symm ▸ C.right_mem)

/-- Outside the exceptional set the split chart identifies the two integral levels. -/
theorem mem_level_iff {p : P} (hp : p ∉ C.exceptional) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂)
    (x : PlaceGroupPoints F D (.inr p)) :
    x ∈ C.levels (.inr p) ↔
      finiteSplitPointEquiv A n p (C.finite p h₁ h₂) x ∈ glIntegralSubgroup F n p := by
  rw [C.level_eq p h₁ h₂ hp]
  let L := integralSubgroup (Fin n) (p.adicCompletionIntegers F).toSubring
  change Units.mapEquiv (C.finite p h₁ h₂).toRingEquiv.toMulEquiv
      (finiteAlgebraPlaceUnitEquiv F A p x) ∈ L ↔
    localGLEquiv F n (.inr p) (finiteSplitPointEquiv A n p (C.finite p h₁ h₂) x) ∈ L
  exact Iff.of_eq (congrArg (· ∈ L) (localGLEquiv_finiteSplitPointEquiv A n p (C.finite p h₁ h₂) x)).symm

private theorem toMatrix_isAdelic (x : awayTwoFinitePlaces F D p₁ p₂) :
    IsAdelicFamily F G (fun j => C.toMatrixLocal j (atPlace F D j x)) := by
  refine isAdelicFamily_map_of_levels F C.toMatrixLocal
    (isUniformlyIntegral_glIntegralFamily F n) ?_ x (C.eventually_mem x)
  filter_upwards [C.exceptional.eventually_cofinite_notMem] with p hp x hx
  rw [C.toMatrixLocal_finite p (C.ne_left hp) (C.ne_right hp)]
  exact (C.mem_level_iff hp (C.ne_left hp) (C.ne_right hp) x).mp hx

private theorem eventually_mem_glLevels (x : AdelicGroupPoints F G) :
    ∀ᶠ p : P in cofinite, atPlace F G (.inr p) x ∈ glIntegralFamily F n (.inr p) := by
  refine (FiniteAdelicGL.eventually_localIntegral F n
    (AdelicGL.finite F n (GeneralLinearGroupPoints.adelicHomeomorph F n x))).mono fun p hp => ?_
  change GlobalizationTensor.finiteComponent F n p (GeneralLinearGroupPoints.adelicHomeomorph F n x) ∈
    FiniteAdelicGL.localIntegral F n p at hp
  rw [GlobalizationTensor.finiteComponent_adelicHomeomorph] at hp
  exact hp

private theorem fromMatrix_isAdelic (x : awayTwoFinitePlaces F G p₁ p₂) :
    IsAdelicFamily F D (fun j => C.fromMatrixLocal j (atPlace F G j x)) := by
  refine isAdelicFamily_map_of_levels F C.fromMatrixLocal C.integral ?_ x
    (eventually_mem_glLevels (F := F) (n := n) x.val)
  filter_upwards [C.exceptional.eventually_cofinite_notMem] with p hp x hx
  rw [C.fromMatrixLocal_finite p (C.ne_left hp) (C.ne_right hp)]
  let e := finiteSplitPointEquiv A n p (C.finite p (C.ne_left hp) (C.ne_right hp))
  change e.symm x ∈ C.levels (.inr p)
  apply (C.mem_level_iff hp (C.ne_left hp) (C.ne_right hp) (e.symm x)).mpr
  change e (e.symm x) ∈ _
  rwa [e.apply_symm_apply]

private theorem fromMatrix_toMatrix (j : Place F) (h₁ : j ≠ .inr p₁) (h₂ : j ≠ .inr p₂) :
    Function.LeftInverse (C.fromMatrixLocal j) (C.toMatrixLocal j) := by
  cases j with
  | inl w => exact (infiniteSplitPointEquiv A n C.infinite w).symm_apply_apply
  | inr p =>
    have hp₁ : p ≠ p₁ := fun h => h₁ (congrArg Sum.inr h)
    have hp₂ : p ≠ p₂ := fun h => h₂ (congrArg Sum.inr h)
    rw [C.fromMatrixLocal_finite p hp₁ hp₂, C.toMatrixLocal_finite p hp₁ hp₂]
    exact (finiteSplitPointEquiv A n p (C.finite p hp₁ hp₂)).symm_apply_apply

private theorem toMatrix_fromMatrix (j : Place F) (h₁ : j ≠ .inr p₁) (h₂ : j ≠ .inr p₂) :
    Function.LeftInverse (C.toMatrixLocal j) (C.fromMatrixLocal j) := by
  cases j with
  | inl w => exact (infiniteSplitPointEquiv A n C.infinite w).apply_symm_apply
  | inr p =>
    have hp₁ : p ≠ p₁ := fun h => h₁ (congrArg Sum.inr h)
    have hp₂ : p ≠ p₂ := fun h => h₂ (congrArg Sum.inr h)
    rw [C.fromMatrixLocal_finite p hp₁ hp₂, C.toMatrixLocal_finite p hp₁ hp₂]
    exact (finiteSplitPointEquiv A n p (C.finite p hp₁ hp₂)).apply_symm_apply

/-- The division and matrix groups have isomorphic full adelic away subgroups. -/
def awayHomeomorph : awayTwoFinitePlaces F D p₁ p₂ ≃ₜ* awayTwoFinitePlaces F G p₁ p₂ :=
  awayTwoFinitePlaceHomeomorph F p₁ p₂
    C.toMatrixLocal C.toMatrix_isAdelic C.fromMatrixLocal C.fromMatrix_isAdelic
    C.fromMatrix_toMatrix C.toMatrix_fromMatrix

theorem atPlace_awayHomeomorph_finite (p : P) (h₁ : p ≠ p₁) (h₂ : p ≠ p₂)
    (x : awayTwoFinitePlaces F D p₁ p₂) :
    atPlace F G (.inr p) (C.awayHomeomorph x) =
      finiteSplitPointEquiv A n p (C.finite p h₁ h₂) (atPlace F D (.inr p) x) := by
  rw [awayHomeomorph, atPlace_awayTwoFinitePlaceHomeomorph, C.toMatrixLocal_finite p h₁ h₂]
  rfl

theorem atPlace_awayHomeomorph_infinite (w : NumberField.InfinitePlace F)
    (x : awayTwoFinitePlaces F D p₁ p₂) :
    atPlace F G (.inl w) (C.awayHomeomorph x) =
      infiniteSplitPointEquiv A n C.infinite w (atPlace F D (.inl w) x) :=
  atPlace_awayTwoFinitePlaceHomeomorph F p₁ p₂
    C.toMatrixLocal C.toMatrix_isAdelic C.fromMatrixLocal C.fromMatrix_isAdelic
    C.fromMatrix_toMatrix C.toMatrix_fromMatrix (.inl w) x

end DivisionAlgebraAwayCharts

end Langlands.TraceFormula
