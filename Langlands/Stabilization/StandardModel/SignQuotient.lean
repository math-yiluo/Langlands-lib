import Langlands.Endoscopy.Parameter.LocalGL
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic

/-! # The tensor-square model of the quotient by scalar signs -/

noncomputable section

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter

/-- Scalar matrices with entries on the diagonal all `1` or all `-1`. -/
def matrixSigns (n : ℕ) : Subgroup (ComplexGL n) where
  carrier := {x | x = 1 ∨ x = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  inv_mem' := by
    rintro x (rfl | rfl) <;> simp

instance (n : ℕ) : (matrixSigns n).Normal where
  conj_mem := by
    rintro x (rfl | rfl) g <;> change _ = 1 ∨ _ = -1 <;> simp

/-- The tensor-square representation in the product basis indexed by `Fin (n*n)`. -/
def tensorSquare (n : ℕ) : ComplexGL n →* ComplexGL (n * n) :=
  let t : ComplexGL n →* Matrix.GeneralLinearGroup (Fin n × Fin n) ℂ :=
    { toFun := fun x => x.kronecker x
      map_one' := Units.ext Matrix.one_kronecker_one
      map_mul' := fun x y => Units.ext (Matrix.mul_kronecker_mul x.val y.val x.val y.val) }
  (Units.mapEquiv (Matrix.reindexRingEquiv ℂ finProdFinEquiv).toMulEquiv).toMonoidHom.comp t

variable {n : ℕ}

theorem tensorSquare_entry (x : ComplexGL n) (i k j l : Fin n) :
    (tensorSquare n x).val (finProdFinEquiv (i,k)) (finProdFinEquiv (j,l)) =
      x.val i j * x.val k l := by
  let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
  change x.val (e.symm (e (i,k))).1 (e.symm (e (j,l))).1 *
    x.val (e.symm (e (i,k))).2 (e.symm (e (j,l))).2 = _
  simp

theorem tensorSquare_eq_one (x : ComplexGL n) :
    tensorSquare n x = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    rcases isEmpty_or_nonempty (Fin n) with he | hne
    · exact Or.inl (Units.ext (Matrix.ext fun j => isEmptyElim j))
    obtain ⟨i⟩ := hne
    have hc (k l : Fin n) : x.val i i * x.val k l = (1 : Matrix (Fin n) (Fin n) ℂ) k l := by
      rw [← tensorSquare_entry, h, ← map_one (tensorSquare n), tensorSquare_entry]
      simp
    have hi := hc i i
    rw [Matrix.one_apply_eq, mul_self_eq_one_iff] at hi
    rcases hi with hi | hi
    · left
      apply Units.ext
      exact Matrix.ext fun k l => by simpa [hi] using hc k l
    · right
      apply Units.ext
      exact Matrix.ext fun k l => by simpa [hi] using congrArg Neg.neg (hc k l)
  · rintro (rfl | rfl)
    · exact map_one _
    · rw [← map_one (tensorSquare n)]
      apply Units.ext
      apply Matrix.ext
      intro a b
      obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv (m := n) (n := n)).surjective a
      obtain ⟨⟨j,l⟩,rfl⟩ := (finProdFinEquiv (m := n) (n := n)).surjective b
      rw [tensorSquare_entry, tensorSquare_entry]
      simp

/-- The matrix group obtained by removing precisely the scalar signs present in `S`. -/
def signImage (S : Subgroup (ComplexGL n)) : Subgroup (ComplexGL (n * n)) :=
  ((tensorSquare n).comp S.subtype).range

/-- The natural quotient homomorphism onto the matrix image. -/
def signProjection (S : Subgroup (ComplexGL n)) : S →* signImage S :=
  ((tensorSquare n).comp S.subtype).rangeRestrict

/-- Identification of the abstract quotient by the scalar signs with its faithful
matrix realization. -/
def signQuotientEquiv (S : Subgroup (ComplexGL n)) :
    S ⧸ (matrixSigns n).comap S.subtype ≃* signImage S :=
  let f := (tensorSquare n).comp S.subtype
  have hk : (matrixSigns n).comap S.subtype = f.ker := by
    ext x
    exact (tensorSquare_eq_one x.val).symm
  (QuotientGroup.quotientMulEquivOfEq hk).trans (QuotientGroup.quotientKerEquivRange f)

@[simp] theorem signQuotientEquiv_mk (S : Subgroup (ComplexGL n)) (x : S) :
    signQuotientEquiv S x = signProjection S x := rfl

end Langlands.Stabilization.StandardModel
