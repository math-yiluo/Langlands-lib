import Langlands.TraceFormula.GeneralLinearWeilAdelicLocalizationStatement
import Langlands.TraceFormula.CyclicAdelicTests
import Langlands.TraceFormula.GlobalizationTensor
import Langlands.TraceFormula.NormOneFinitePlaceSplit
import Langlands.Global.NumberFieldAdeleTensorNorm

/-! # Place coordinates and insertions for the adelic Weil comparison -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Global Global.AdelicGroupPoints Global.AdelicFunctoriality
open scoped FiniteExtension

universe u

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] (v : FinitePlace K) (w : FinitePlacesAbove L v)

local notation "Eᵥ" => LocalBaseChangeAlgebra K L (Sum.inr v)
local notation "Lᵥ" => FiniteCompletion L w.val

/-- On the completed tensor, take the coefficient at the upper place. -/
def finiteTensorComponent : Eᵥ →+* Lᵥ :=
  (Pi.evalRingHom _ w).comp (finiteTensorMap (L := L) v).toRingHom

variable (n : ℕ)

/-- The corresponding map on invertible matrices. -/
def finiteTensorMatrixComponent : GeneralLinear n Eᵥ →* FiniteLocalGL L n w.val :=
  Matrix.GeneralLinearGroup.map (finiteTensorComponent K L v w)

private def adelicProjectionToTensor (p : Place K) : Adeles L →+* LocalBaseChangeAlgebra K L p :=
  (localSwap K L p).toRingHom.comp
    ((Algebra.TensorProduct.lTensor (S := L) L (adeleProjection K p)).toRingHom.comp
      (numberFieldAdeleTensorEquiv K L).symm.toRingHom)

private theorem finiteTensorComponent_adelicProjectionToTensor (z : Adeles L) :
    finiteTensorComponent K L v w (adelicProjectionToTensor K L (.inr v) z) =
      finiteProjection L w.val z := by
  have h := finiteTensorEvaluation K L v ((numberFieldAdeleTensorEquiv K L).symm z) w
  change finiteTensorComponent K L v w (adelicProjectionToTensor K L (.inr v) z) =
    finiteProjection L w.val
      (numberFieldAdeleTensorEquiv K L ((numberFieldAdeleTensorEquiv K L).symm z)) at h
  rwa [AlgEquiv.apply_symm_apply] at h

variable [FiniteDimensional K L]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- The upper finite place component of the adelic matrix is obtained by
projecting the lower localized tensor matrix to that upper place. -/
theorem finiteComponent_cyclicWeilAdelicMap
    (h : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (g : AdelicGroupPoints K (cyclicWeilGroup K L n)) :
    GlobalizationTensor.finiteComponent L n w.val (cyclicWeilAdelicMap K L n g) =
      finiteTensorMatrixComponent K L v w n
        (localPointsEquiv K L n (.inr v) (atPlace K (cyclicWeilGroup K L n) (.inr v) g)) := by
  have hg :
      Matrix.GeneralLinearGroup.map (adelicProjectionToTensor K L (.inr v))
          (cyclicWeilAdelicMap K L n g) =
        localPointsEquiv K L n (.inr v) (atPlace K (cyclicWeilGroup K L n) (.inr v) g) :=
    h K L n g (.inr v)
  rw [← hg]
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact (finiteTensorComponent_adelicProjectionToTensor K L v w
    (cyclicWeilAdelicMap K L n g i j)).symm

set_option hygiene false in
local notation "W" => cyclicWeilGroup K L n

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- Insertion at a lower finite place fixes the upper coordinates over other finite places. -/
theorem finiteComponent_cyclicWeilAdelicMap_ofPlace_of_ne
    (h : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (p : FinitePlace K) (hp : v ≠ p) (x : PlaceGroupPoints K W (.inr p)) :
    GlobalizationTensor.finiteComponent L n w.val
      (cyclicWeilAdelicMap K L n (AdelicGroupPoints.ofPlace K W (.inr p) x)) = 1 := by
  rw [finiteComponent_cyclicWeilAdelicMap K L v w n h,
    atPlace_ofPlace_of_ne K W _ _ (fun he => hp (Sum.inr.inj he)), map_one, map_one]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
/-- Insertion at a lower finite place has trivial upper archimedean component. -/
theorem infinite_cyclicWeilAdelicMap_ofPlace
    (h : GeneralLinearWeilAdelicLocalizationStatement.{u})
    (p : FinitePlace K) (x : PlaceGroupPoints K W (.inr p)) :
    AdelicGL.infinite L n (cyclicWeilAdelicMap K L n (AdelicGroupPoints.ofPlace K W (.inr p) x)) =
      1 := by
  let g := AdelicGroupPoints.ofPlace K W (.inr p) x
  apply Units.ext
  apply Matrix.ext
  intro i j
  funext w
  let v := w.comap (algebraMap K L)
  let w' : InfinitePlacesAbove L v := ⟨w, ⟨rfl⟩⟩
  have he :
      Matrix.GeneralLinearGroup.map (adelicProjectionToTensor K L (.inl v))
        (cyclicWeilAdelicMap K L n g) = 1 := by
    have he' : Matrix.GeneralLinearGroup.map (adelicProjectionToTensor K L (.inl v))
        (cyclicWeilAdelicMap K L n g) =
        localPointsEquiv K L n (.inl v) (atPlace K W (.inl v) g) := h K L n g (.inl v)
    rw [he', show atPlace K W (.inl v) g = 1 from
      atPlace_ofPlace_of_ne K W _ _ (by simp) x, map_one]
  let z := cyclicWeilAdelicMap K L n g i j
  have hz : infiniteTensorEquiv (L := L) v (adelicProjectionToTensor K L (.inl v) z) w' =
      infiniteProjection L w z := by
    have hz' := infiniteTensorEvaluation K L v ((numberFieldAdeleTensorEquiv K L).symm z) w'
    change _ = infiniteProjection L w
      (numberFieldAdeleTensorEquiv K L ((numberFieldAdeleTensorEquiv K L).symm z)) at hz'
    rw [AlgEquiv.apply_symm_apply] at hz'
    exact hz'
  change infiniteProjection L w z = _
  rw [← hz, show adelicProjectionToTensor K L (.inl v) z =
    (1 : GeneralLinear n (LocalBaseChangeAlgebra K L (.inl v))) i j from
    congrArg (fun a : GeneralLinear n (LocalBaseChangeAlgebra K L (.inl v)) => a.val i j) he]
  simp only [Units.val_one, Matrix.one_apply]
  split_ifs
  · change (infiniteTensorEquiv (L := L) v 1) w' = 1
    rw [map_one]
    rfl
  · change (infiniteTensorEquiv (L := L) v 0) w' = 0
    rw [map_zero]
    rfl

end Langlands.TraceFormula
