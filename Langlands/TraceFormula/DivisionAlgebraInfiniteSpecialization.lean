import Langlands.TraceFormula.DivisionAlgebraAwayCharts
import Langlands.Global.AdelicOpenIwasawaCompact

/-! # Specializing the infinite adelic chart to its local factors -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme

variable {F : Type} [Field F] [NumberField F]
  {A : Type} [Ring A] [Algebra F A] [FiniteDimensional F A] {n : ℕ}

local notation "R" => InfiniteAdeleRing F
local notation "M" => fun S => Matrix (Fin n) (Fin n) S
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "D" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)

local instance specializationMatrixIsAffine : IsAffine (G).X.left :=
  GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance specializationMatrixFiniteType : LocallyOfFiniteType (G).X.hom :=
  have := GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)
  inferInstance

omit [NumberField F] [FiniteDimensional F A] in
/-- The specialized chart and evaluation of the entries of the infinite matrix chart
give the same element at each infinite completion. -/
theorem infiniteCompletionMatrixChart_map
    (s : R ⊗[F] A ≃ₐ[R] M R) (w : NumberField.InfinitePlace F) (a : R ⊗[F] A) :
    infiniteCompletionMatrixChart s w
      (Algebra.TensorProduct.map
        (Pi.evalAlgHom F (fun w : NumberField.InfinitePlace F => w.Completion) w)
        (AlgHom.id F A) a) =
      (s a).map (Pi.evalRingHom (fun w : NumberField.InfinitePlace F => w.Completion) w) := by
  let K := w.Completion
  let φ := Pi.evalAlgHom F (fun w : NumberField.InfinitePlace F => w.Completion) w
  let : Algebra R K := φ.toRingHom.toAlgebra
  let : IsScalarTower F R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  change infiniteCompletionMatrixChart s w (Algebra.TensorProduct.map φ (AlgHom.id F A) a) =
    (s a).map φ.toRingHom
  induction a using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    exact (map_add φ.toRingHom.mapMatrix (s a) (s b)).symm
  | tmul r x =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change (matrixEquivTensor (Fin n) R K).symm (φ r ⊗ₜ[R] s (1 ⊗ₜ[F] x)) =
      (s (r ⊗ₜ[F] x)).map φ.toRingHom
    rw [matrixEquivTensor_apply_symm]
    have ht : r ⊗ₜ[F] x = r • ((1 : R) ⊗ₜ[F] x) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ht, show s (r • ((1 : R) ⊗ₜ[F] x)) = r • s (1 ⊗ₜ[F] x) from
      s.toLinearEquiv.map_smul r _]
    apply Matrix.ext
    intro i j
    exact (map_mul φ r (s (1 ⊗ₜ[F] x) i j)).symm

/-- In local matrix coordinates, the point equivalence induced by a specialized
infinite chart is evaluation of the infinite matrix at that place. -/
theorem localGLEquiv_infiniteSplitPointEquiv_atPlace
    (s : R ⊗[F] A ≃ₐ[R] M R) (w : NumberField.InfinitePlace F)
    (x : InfiniteAdelicGroupPoints F D) :
    localGLEquiv F n (.inl w)
      (infiniteSplitPointEquiv A n s w (InfiniteAdelicGroupPoints.atPlace F D w x)) =
    Matrix.GeneralLinearGroup.map
      (Pi.evalRingHom (fun w : NumberField.InfinitePlace F => w.Completion) w)
      (Units.mapEquiv s.toRingEquiv.toMulEquiv (finiteAlgebraInfiniteUnitEquiv F A x)) := by
  let ψ := Pi.evalAlgHom F (fun w : NumberField.InfinitePlace F => w.Completion) w
  let e := localGLHomeomorph F n (.inl w)
  let v := InfiniteAdelicGroupPoints.atPlace F D w x
  let b := Module.finBasis F A
  have he : localGLEquiv F n (.inl w) (infiniteSplitPointEquiv A n s w v) =
      Units.mapEquiv (infiniteCompletionMatrixChart s w).toRingEquiv.toMulEquiv
        (FiniteAlgebraUnits.affinePointsEquiv b (placeCompletion F (.inl w)) v) :=
    e.apply_symm_apply _
  rw [he]
  have hn : FiniteAlgebraUnits.affinePointsEquiv b (placeCompletion F (.inl w)) v =
      Units.map (Algebra.TensorProduct.map ψ (AlgHom.id F A)).toMonoidHom
        (finiteAlgebraInfiniteUnitEquiv F A x) :=
    FiniteAlgebraUnits.affinePointsEquiv_naturality b (CommAlgCat.ofHom ψ) x
  rw [hn]
  apply Units.ext
  exact infiniteCompletionMatrixChart_map s w (finiteAlgebraInfiniteUnitEquiv F A x).val

namespace DivisionAlgebraAwayCharts

variable {p₁ p₂ : Langlands.Global.FinitePlace F} (C : DivisionAlgebraAwayCharts A n p₁ p₂)

/-- At the infinite adeles the away isomorphism is the prescribed infinite chart. -/
theorem infinite_awayHomeomorph (x : awayTwoFinitePlaces F D p₁ p₂) :
    GeneralLinearGroupPoints.infiniteEquiv F n
      (AdelicGroupPoints.infinite F G (C.awayHomeomorph x)) =
      Units.mapEquiv C.infinite.toRingEquiv.toMulEquiv
        (finiteAlgebraInfiniteUnitEquiv F A (AdelicGroupPoints.infinite F D x)) := by
  let y := C.awayHomeomorph x
  let z := Units.mapEquiv C.infinite.toRingEquiv.toMulEquiv
    (finiteAlgebraInfiniteUnitEquiv F A (AdelicGroupPoints.infinite F D x))
  have h (w : NumberField.InfinitePlace F) :
      Matrix.GeneralLinearGroup.map
        (Pi.evalRingHom (fun w : NumberField.InfinitePlace F => w.Completion) w)
        (GeneralLinearGroupPoints.infiniteEquiv F n (AdelicGroupPoints.infinite F G y)) =
        Matrix.GeneralLinearGroup.map
          (Pi.evalRingHom (fun w : NumberField.InfinitePlace F => w.Completion) w) z := by
    refine (GeneralLinearGroupPoints.infinitePlaceHomeomorph_atPlace F n
      (AdelicGroupPoints.infinite F G y) w).symm.trans ?_
    change localGLEquiv F n (.inl w)
      (InfiniteAdelicGroupPoints.atPlace F G w (AdelicGroupPoints.infinite F G y)) = _
    rw [← atInfinitePlace_eq_atPlace_infinite]
    change localGLEquiv F n (.inl w) (atPlace F G (.inl w) (C.awayHomeomorph x)) = _
    rw [C.atPlace_awayHomeomorph_infinite]
    change localGLEquiv F n (.inl w)
      (infiniteSplitPointEquiv A n C.infinite w (atInfinitePlace F D w x)) = _
    rw [atInfinitePlace_eq_atPlace_infinite]
    exact localGLEquiv_infiniteSplitPointEquiv_atPlace C.infinite w (AdelicGroupPoints.infinite F D x)
  apply Units.ext
  apply Matrix.ext
  intro i j
  funext w
  exact congrArg (fun a : GeneralLinear n w.Completion => a.val i j) (h w)

end DivisionAlgebraAwayCharts

end Langlands.TraceFormula
