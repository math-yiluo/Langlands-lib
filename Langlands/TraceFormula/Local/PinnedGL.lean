import Langlands.TraceFormula.Local.EquisingularJ
import Langlands.GroupScheme.Dynamic.GeneralLinearRationalPoints
import Langlands.GroupScheme.GeneralLinearContragredient
import Langlands.GroupScheme.GeneralLinearSmoothProof

/-! # The pinned twist of `GL₂` over a field

The general linear group `GL₂` over a field `F` with the automorphism
`θ(g) = J ᵗg⁻¹ J⁻¹`, `J = [[0, 1], [-1, 0]]`: the transpose inverse followed by the inner
automorphism of `J`. It fixes the standard pinning of `GL₂` and is not inner, since it
inverts the centre. This module records the group, the twist and the matrices used to
describe its twisted conjugation. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.Local.PinnedGL

universe u

variable (F : Type u) [Field F]

/-- The general linear group scheme `GL₂` over `F`. -/
abbrev group : GroupScheme (Spec (CommRingCat.of F)) :=
  GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)

/-- `GL₂` is locally of finite type over `F`. -/
theorem locallyOfFiniteType : LocallyOfFiniteType (group F).X.hom := by
  have := GeneralLinear.smoothStatement (Fin 2) (CommRingCat.of F)
  infer_instance

/-- The scheme underlying `GL₂` is affine. -/
theorem isAffine : IsAffine (group F).X.left := GeneralLinear.isAffine_groupScheme (Fin 2) _

/-- The rational points of `GL₂` as invertible `2 × 2` matrices over `F`. -/
abbrev points : rationalPoints (group F) ≃* GL (Fin 2) F :=
  GeneralLinear.rationalPointsEquiv 2 (CommRingCat.of F)

/-- The alternating matrix `J = [[0, 1], [-1, 0]]` of the pinned twist. -/
def J : GL (Fin 2) F where
  val := !![0, 1; -1, 0]
  inv := !![0, -1; 1, 0]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The pinned automorphism `θ(g) = J ᵗg⁻¹ J⁻¹` of `GL₂`: the transpose inverse followed by
the inner automorphism of the rational point `J`. -/
def twist : group F ≅ group F :=
  adjointAt (GeneralLinear.contragredientIso (Fin 2) (CommRingCat.of F)) ((points F).symm (J F))

/-- The upper triangular unipotent matrix `[[1, b], [0, 1]]`. -/
def upper (b : F) : GL (Fin 2) F where
  val := !![1, b; 0, 1]
  inv := !![1, -b; 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The central rational point `c · 1` of `GL₂`. -/
def centralPoint (c : Fˣ) : rationalPoints (group F) :=
  (points F).symm (Units.map (algebraMap F (Matrix (Fin 2) (Fin 2) F)).toMonoidHom c)

end Langlands.TraceFormula.Local.PinnedGL
