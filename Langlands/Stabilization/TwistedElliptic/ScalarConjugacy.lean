import Langlands.Stabilization.TwistedElliptic.InnerForm
import Langlands.GroupScheme.Quaternionic.ScalarNormOnePoints
import Langlands.GroupScheme.OrthogonalMatrix.Comparison
import Langlands.GroupScheme.BilinearCoordinateBaseChange
import Langlands.LinearAlgebra.GramQuadraticComparison
import Mathlib.LinearAlgebra.QuadraticForm.AlgClosed

/-! # Geometric conjugacy of determinant-one scalar isometry groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Quaternionic FirstKindInvolution ScalarNormOnePoints
open Langlands.LinearAlgebra.OrthogonalCocycleDescent
open OrthogonalMatrix (IsAlt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {i : Type} [Fintype i] [DecidableEq i]

namespace ScalarConjugacy

/-- Congruence of the polar matrices over the closure gives congruence
modulo alternating matrices for the original representatives. -/
theorem exists_congruence {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
    {D Q : Matrix i i L} (hd : IsUnit (D + Dᵀ)) (hq : IsUnit (Q + Qᵀ)) :
    ∃ P : GL i L, IsAlt (P.val * D * P.valᵀ - Q) := by
  let : Invertible (2 : L) := invertibleOfNonzero two_ne_zero
  have sep {B : Matrix i i L} (hb : Bᵀ = B) (hu : IsUnit B) :
      (QuadraticMap.associated B.toQuadraticForm').SeparatingLeft := by
    change (QuadraticMap.associatedHom L (LinearMap.BilinMap.toQuadraticMap
      (Matrix.toLinearMap₂' L (S₁ := L) (S₂ := L) B))).SeparatingLeft
    rw [QuadraticMap.associated_left_inverse L (bilinear_symm_of_matrix_symm hb)]
    exact (LinearMap.nondegenerate_toLinearMap₂'_iff_det_ne_zero.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero).1
  have symm (B : Matrix i i L) : (B + Bᵀ)ᵀ = B + Bᵀ := by
    rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  obtain ⟨P, hP⟩ := gramCongruent_of_equivalent (symm Q) (symm D)
    (QuadraticForm.equivalent_of_isAlgClosed _ _ (sep (symm Q) hq) (sep (symm D) hd))
  let M := P.val * D * P.valᵀ - Q
  have hM : M + Mᵀ = 0 := by
    calc
      _ = gramTransform P (D + Dᵀ) - (Q + Qᵀ) := by
        simp only [M, gramTransform, Matrix.transpose_sub, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        abel
      _ = 0 := sub_eq_zero.mpr hP
  refine ⟨P, (OrthogonalMatrix.isAlt_iff M).mpr ⟨hM, fun a => ?_⟩⟩
  apply (isUnit_of_invertible (2 : L)).mul_left_cancel (c := 0)
  rw [mul_zero, two_mul]
  exact congrArg (fun B : Matrix i i L => B a a) hM

variable {F L : Type} [Field F] [Field L] [Algebra F L] [Nonempty i]
  (D Q : Matrix i i F) (P : GL i L)
  (hP : IsAlt (P.val * D.map (algebraMap F L) * P.valᵀ - Q.map (algebraMap F L)))

local notation "d" => (Submodule.Quotient.mk D : QuadraticForms (scalar F) i)
local notation "q" => (Submodule.Quotient.mk Q : QuadraticForms (scalar F) i)
local notation "b" => algebraBaseMap F L
local notation "S" => Spec (CommRingCat.of L)

private def basisAt (T : Over S) : GL i Γ(T.left, ⊤) :=
  Matrix.GeneralLinearGroup.map (algebraMap L ((algΓ (CommRingCat.of L)).obj T).unop) P

include hP in
private theorem mem_iff (T : Over S) (g : GL i Γ(T.left, ⊤)) :
    MulAut.conj (basisAt P T) g ∈ (matrix q ((Over.map b).obj T)).range ↔
      g ∈ (matrix d ((Over.map b).obj T)).range := by
  let f : L →+* Γ(T.left, ⊤) := algebraMap L ((algΓ (CommRingCat.of L)).obj T).unop
  let a : F →+* Γ(T.left, ⊤) :=
    algebraMap F ((algΓ (CommRingCat.of F)).obj ((Over.map b).obj T)).unop
  have ha : f.comp (algebraMap F L) = a := RingHom.ext fun x =>
    (BilinearCoordinate.algebraMap_baseChange (CommRingCat.ofHom (algebraMap F L)) T x).symm
  have h := hP.map f
  rw [Matrix.map_sub _ (_root_.map_sub _), Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
    Matrix.map_map, Matrix.map_map] at h
  change IsAlt ((basisAt P T).val * D.map (f.comp (algebraMap F L)) * (basisAt P T).valᵀ -
    Q.map (f.comp (algebraMap F L))) at h
  rw [ha] at h
  rw [mem_range_matrix_iff q Q rfl, mem_range_matrix_iff d D rfl]
  refine and_congr (OrthogonalMatrix.isAlt_conj_sub_iff (basisAt P T).inv_val h g.val) ?_
  have hd : Matrix.GeneralLinearGroup.det (MulAut.conj (basisAt P T) g) =
      Matrix.GeneralLinearGroup.det g := by
    simp only [MulAut.conj_apply, _root_.map_mul, _root_.map_inv, mul_assoc]
    rw [mul_left_comm, mul_inv_cancel, mul_one]
  exact iff_of_eq (congrArg (fun z => Units.val z = 1) hd)

private def transport (T : Over S) :
    (((Over.map b).obj T) ⟶ ((scalar F).normOneIsometryGroup d).X) ≃*
      (((Over.map b).obj T) ⟶ ((scalar F).normOneIsometryGroup q).X) :=
  pointsEquiv d q _ (MulAut.conj (basisAt P T)) (mem_iff D Q P hP T)

include hP in
private theorem naturality {T T' : Over S} (a : T' ⟶ T)
    (x : ((Over.map b).obj T) ⟶ ((scalar F).normOneIsometryGroup d).X) :
    transport D Q P hP T' ((Over.map b).map a ≫ x) =
      (Over.map b).map a ≫ transport D Q P hP T x := by
  apply matrix_injective
  simp only [transport, matrix_pointsEquiv, matrix_naturality, MulAut.conj_apply,
    _root_.map_mul, _root_.map_inv]
  have ha : basisAt P T' = Matrix.GeneralLinearGroup.map a.left.appTop.hom (basisAt P T) := by
    have e : algebraMap L ((algΓ (CommRingCat.of L)).obj T').unop =
        a.left.appTop.hom.comp (algebraMap L ((algΓ (CommRingCat.of L)).obj T).unop) :=
      ((algΓ (CommRingCat.of L)).map a).unop.hom.comp_algebraMap.symm
    unfold basisAt
    rw [e]
    rfl
  rw [ha]
  rfl

/-- Conjugacy of scalar norm-one groups after extending the field to one
over which the matrices are congruent modulo alternating matrices. -/
def isoOfCongruence (h : IsAlt (P.val * D.map (algebraMap F L) * P.valᵀ -
    Q.map (algebraMap F L))) :
    (GroupScheme.baseChange b).obj ((scalar F).normOneIsometryGroup d) ≅
    (GroupScheme.baseChange b).obj ((scalar F).normOneIsometryGroup q) :=
  isoOfPoints (fun T => (baseChangePointsEquiv b _ T).trans
    ((transport D Q P h T).trans (baseChangePointsEquiv b _ T).symm)) (by
      intro T T' a x
      apply (baseChangePointsEquiv b _ T').injective
      simp only [MulEquiv.trans_apply, baseChangePointsEquiv_naturality,
        MulEquiv.apply_symm_apply, naturality])

end ScalarConjugacy

variable {F : Type} [Field F] [CharZero F] [Nonempty i]

/-- Nondegenerate scalar forms of a common size give geometrically
isomorphic determinant-one groups. -/
def scalarNormOneGeometricIso {q r : (scalar F).QuadraticForms i}
    (hq : (scalar F).IsNondegenerateQuadratic q) (hr : (scalar F).IsNondegenerateQuadratic r) :
    overClosure ((scalar F).normOneIsometryGroup q) ≅
      overClosure ((scalar F).normOneIsometryGroup r) := by
  let D := q.out
  let Q := r.out
  rw [← Submodule.Quotient.mk_out q] at hq ⊢
  rw [← Submodule.Quotient.mk_out r] at hr ⊢
  rw [isNondegenerateQuadratic_scalar_mk_iff] at hq hr
  let f := algebraMap F (AlgebraicClosure F)
  have hu (B : Matrix i i F) (hu : IsUnit (B + Bᵀ)) : IsUnit (B.map f + (B.map f)ᵀ) := by
    have h := hu.map f.mapMatrix
    rwa [_root_.map_add, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      Matrix.transpose_map] at h
  have e := ScalarConjugacy.exists_congruence (hu D hq) (hu Q hr)
  exact ScalarConjugacy.isoOfCongruence D Q e.choose e.choose_spec

end Langlands.Stabilization.TwistedElliptic
