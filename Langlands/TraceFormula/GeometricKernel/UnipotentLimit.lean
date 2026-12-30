import Langlands.TraceFormula.GeometricKernel.Classes
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.Dynamic.GeneralLinearDiagonalCocharacterLimitProof
import Langlands.GroupScheme.Dynamic.GeneralLinearCocharacterDiagonal
import Langlands.GroupScheme.MatrixRepresentationConjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Unipotence passes from a limit to the element

If the conjugation orbit `t ↦ χ(t) g χ(t)⁻¹` of a rational point `g` under a cocharacter `χ`
has a limit `l` at `t = 0` and `l` is unipotent, then `g` is unipotent. In particular the
product of a unipotent rational point of the centralizer `Z(χ)` and a rational point of
`U(χ)` is unipotent.
-/

noncomputable section

universe w

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme

section Matrix

variable {A : Type*} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (e : n → ℤ)

/-- A block upper triangular matrix for the weights `e` has the characteristic polynomial of
its block diagonal part. -/
theorem charpoly_blockDiagonalPart {M : Matrix n n A}
    (hM : M.BlockTriangular (OrderDual.toDual ∘ e)) :
    (GeneralLinear.blockDiagonalPart A e M).charpoly = M.charpoly := by
  have hD : (GeneralLinear.blockDiagonalPart A e M).BlockTriangular
      (OrderDual.toDual ∘ e) := by
    intro i j hij
    have hne : e i ≠ e j := by
      intro h
      rw [Function.comp_apply, Function.comp_apply, h] at hij
      exact lt_irrefl _ hij
    simp [GeneralLinear.blockDiagonalPart_apply, hne]
  rw [hD.charpoly, hM.charpoly]
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 1
  ext i j
  have heq : e i = e j := OrderDual.toDual.injective (i.2.trans j.2.symm)
  simp [Matrix.toSquareBlock_def, GeneralLinear.blockDiagonalPart_apply, heq]

/-- Over a domain, a block upper triangular matrix `M` for the weights `e` such that the block
diagonal part of `M` minus the identity is nilpotent is itself unipotent. -/
theorem isNilpotent_sub_one_of_blockDiagonalPart [IsDomain A] {M : Matrix n n A}
    (hM : M.BlockTriangular (OrderDual.toDual ∘ e))
    (hD : IsNilpotent (GeneralLinear.blockDiagonalPart A e M - 1)) :
    IsNilpotent (M - 1) := by
  have hN : (M - 1).BlockTriangular (OrderDual.toDual ∘ e) :=
    hM.sub Matrix.blockTriangular_one
  have hpart : GeneralLinear.blockDiagonalPart A e (M - 1) =
      GeneralLinear.blockDiagonalPart A e M - 1 := by
    ext i j
    simp only [GeneralLinear.blockDiagonalPart_apply, Matrix.sub_apply]
    split_ifs with h
    · rfl
    · rw [Matrix.one_apply_ne (fun hij => h (congrArg e hij)), sub_zero]
  have hchar : (M - 1).charpoly = X ^ Fintype.card n := by
    rw [← charpoly_blockDiagonalPart e hN, hpart]
    exact sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hD).eq_zero
  refine ⟨Fintype.card n, ?_⟩
  have h := Matrix.aeval_self_charpoly (M - 1)
  rwa [hchar, map_pow, aeval_X] at h

end Matrix

/-- If a conjugate `U X U⁻¹` minus one is nilpotent, so is `X - 1`. -/
theorem isNilpotent_sub_one_of_conj {A : Type*} [Ring A] (U : Aˣ) {X : A}
    (h : IsNilpotent ((U : A) * X * (↑U⁻¹ : A) - 1)) : IsNilpotent (X - 1) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have h1 : (U : A) * X * (↑U⁻¹ : A) - 1 = (U : A) * (X - 1) * (↑U⁻¹ : A) := by
    rw [mul_sub, sub_mul, mul_one, Units.mul_inv]
  rw [h1, Units.conj_pow] at hk
  have h2 := congrArg (fun y => (↑U⁻¹ : A) * y * (U : A)) hk
  simpa [mul_assoc] using h2

variable {F : Type w} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- **Unipotence of points with unipotent limit.** If the conjugation orbit of a rational point
`g` under a cocharacter `χ` has the limit `l` at `t = 0` and `l` is unipotent, then `g` is
unipotent. -/
theorem isUnipotentSection_of_hasLimit
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) {g l : rationalPoints G}
    (hl : Dynamic.HasLimit χ g l) (hu : IsUnipotentSection l) : IsUnipotentSection g := by
  intro r ρ
  obtain ⟨B, e, hB⟩ := GeneralLinear.exists_innerIso_comp_eq_diagonalCocharacter F (χ ≫ ρ)
  have hχ : χ ≫ ρ.conjugate B =
      GeneralLinear.diagonalCocharacter (Fin r) (CommRingCat.of F) e := by
    rw [← hB, Category.assoc]
    rfl
  have h := Dynamic.HasLimit.comp_hom χ (ρ.conjugate B) hl
  rw [hχ] at h
  obtain ⟨hg, hgl⟩ :=
    (GeneralLinear.diagonalCocharacterLimit (Fin r) (CommRingCat.of F) e _ _ _).mp h
  have hmat : ∀ x : rationalPoints G,
      ((ρ.conjugate B).rationalMatrix x : Matrix (Fin r) (Fin r) F) =
        (GeneralLinear.pointsEquiv (Fin r) (CommRingCat.of F)
          (Over.mk (𝟙 (Spec (CommRingCat.of F)))) (x ≫ (ρ.conjugate B).hom.hom)).val.map
            (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom :=
    fun _ => rfl
  have hM : ((ρ.conjugate B).rationalMatrix g : Matrix (Fin r) (Fin r) F).BlockTriangular
      (OrderDual.toDual ∘ e) := by
    intro i j hij
    rw [hmat, Matrix.map_apply, (GeneralLinear.mem_blockParabolic e).mp hg i j hij, map_zero]
  have hL : ((ρ.conjugate B).rationalMatrix l : Matrix (Fin r) (Fin r) F) =
      GeneralLinear.blockDiagonalPart F e ((ρ.conjugate B).rationalMatrix g) := by
    ext i j
    rw [hmat, hmat, hgl, GeneralLinear.coe_blockLeviProjection]
    simp only [Matrix.map_apply, GeneralLinear.blockDiagonalPart_apply]
    split_ifs <;> simp
  have hnil := isNilpotent_sub_one_of_blockDiagonalPart e hM (by rw [← hL]; exact hu r _)
  have hconj : (ρ.conjugate B).rationalMatrix g =
      Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom
          (GeneralLinear.pointsEquiv (Fin r) (CommRingCat.of F) (Over.mk (𝟙 _))
            ((GeneralLinear.groupScheme (Fin r) (CommRingCat.of F)).constantPoint B
              (Over.mk (𝟙 _)))) *
        ρ.rationalMatrix g *
        (Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom
          (GeneralLinear.pointsEquiv (Fin r) (CommRingCat.of F) (Over.mk (𝟙 _))
            ((GeneralLinear.groupScheme (Fin r) (CommRingCat.of F)).constantPoint B
              (Over.mk (𝟙 _)))))⁻¹ := by
    simp only [MatrixRepresentation.rationalMatrix, MonoidHom.comp_apply]
    rw [MatrixRepresentation.conjugate_pointMatrix, map_mul, map_mul, map_inv]
  rw [hconj, Units.val_mul, Units.val_mul] at hnil
  exact isNilpotent_sub_one_of_conj _ hnil

/-- The product of a unipotent rational point of the centralizer `Z(χ)` of a cocharacter `χ`
and a rational point of `U(χ)` is unipotent. -/
theorem isUnipotentSection_mul_of_mem_unipotent
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) {u w : rationalPoints G}
    (hu : u ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)))
    (hw : w ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)))
    (hu' : IsUnipotentSection u) : IsUnipotentSection (u * w) := by
  refine isUnipotentSection_of_hasLimit χ ?_ hu'
  obtain ⟨e, he, he0⟩ := Dynamic.hasLimit_of_mem_centralizer χ hu
  obtain ⟨e', he', he0'⟩ := (Dynamic.mem_unipotent χ).mp hw
  refine ⟨e * e', he.mul χ he', ?_⟩
  rw [Dynamic.evalZero_mul, he0, he0', mul_one]

end Langlands.TraceFormula.GeometricKernel
