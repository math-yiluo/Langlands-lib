import Langlands.TraceFormula.GeometricKernel.PointJordan
import Langlands.GroupScheme.Dynamic.GeneralLinearCocharacterDiagonal
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof

/-! # Points of split tori are semisimple in every representation -/

noncomputable section

universe w

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme

section Matrix

variable {F : Type w} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A diagonal matrix is semisimple: it is killed by a product of distinct linear factors. -/
theorem isSemisimple_toLin'_diagonal (d : κ → F) :
    Module.End.IsSemisimple (Matrix.toLin' (Matrix.diagonal d)) := by
  classical
  let S := Finset.univ.image d
  let p : F[X] := ∏ z ∈ S, (X - Polynomial.C z)
  have hp : p.Separable :=
    separable_prod_X_sub_C_iff'.mpr (fun _ _ _ _ h => h)
  have h (i : κ) : aeval (d i) p = 0 := by
    change (aeval (d i)) (∏ z ∈ S, (X - Polynomial.C z)) = 0
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i))
    simp
  have hd : aeval (Matrix.diagonal d) p = 0 := by
    change aeval (Matrix.diagonalAlgHom F d) p = 0
    rw [aeval_algHom_apply, aeval_pi]
    change Matrix.diagonal (fun i => aeval (d i) p) = 0
    simp only [h, Matrix.diagonal_zero]
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
  change aeval (Matrix.toLinAlgEquiv' (Matrix.diagonal d)) p = 0
  rw [aeval_algHom_apply, hd, map_zero]

/-- Semisimplicity is invariant under conjugation by an invertible matrix. -/
theorem isSemisimple_toLin'_of_mul_eq {M D : Matrix κ κ F} (C : GL κ F)
    (h : M * (C : Matrix κ κ F) = (C : Matrix κ κ F) * D)
    (hD : Module.End.IsSemisimple (Matrix.toLin' D)) :
    Module.End.IsSemisimple (Matrix.toLin' M) := by
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv
    (Units.map Matrix.toLinAlgEquiv'.toMonoidHom C)
  have h' : e.toLinearMap ∘ₗ Matrix.toLin' D = Matrix.toLin' M ∘ₗ e.toLinearMap := by
    change Matrix.toLinAlgEquiv' (C : Matrix κ κ F) * Matrix.toLinAlgEquiv' D =
      Matrix.toLinAlgEquiv' M * Matrix.toLinAlgEquiv' (C : Matrix κ κ F)
    rw [← map_mul, ← map_mul, h]
  exact (e.isSemisimple_iff _ _ h').mp hD

end Matrix

variable {F : Type w} [Field F]

/-- Every rational point of a split torus is semisimple in every matrix representation. -/
theorem isSemisimpleSection_splitTorus (I : Type w) [Fintype I] [DecidableEq I]
    (x : rationalPoints (splitTorus (Spec (CommRingCat.of F)) I)) :
    IsSemisimpleSection x := by
  intro r ρ
  obtain ⟨B, w, hB⟩ := GeneralLinear.CocharacterDiagonal.exists_diagonalizingMatrix I ρ
  let p := Langlands.AlgebraicGeometry.PointTopology.rationalPointEquiv F (splitTorus (Spec (CommRingCat.of F)) I).X x
  have hm : ρ.rationalMatrix x = GeneralLinear.CocharacterDiagonal.matrixAt I ρ
      (splitTorus.algebraPointsEquiv I F p) := by
    rw [JordanComponents.rationalMatrix_eq_affineMatrix,
      GeneralLinear.CocharacterDiagonal.matrixAt, MulEquiv.symm_apply_apply]
  have h := hB F (splitTorus.algebraPointsEquiv I F p)
  rw [← hm] at h
  set C := Matrix.GeneralLinearGroup.map (algebraMap F F) B
  set D := GeneralLinear.CocharacterDiagonal.diagonalMatrix
    (fun j => splitTorus.exponentValue I (splitTorus.algebraPointsEquiv I F p)
      (Multiplicative.ofAdd (w j)))
  have hMC : ρ.rationalMatrix x * C = C * D := by
    rw [← h]
    group
  refine isSemisimple_toLin'_of_mul_eq C (congrArg Units.val hMC) ?_
  exact isSemisimple_toLin'_diagonal (fun a =>
    ((splitTorus.exponentValue I (splitTorus.algebraPointsEquiv I F p)
      (Multiplicative.ofAdd (w a)) : Fˣ) : F))

/-- Every rational point of a group isomorphic to a split torus is semisimple in every matrix
representation. -/
theorem isSemisimpleSection_of_isSplitTorus {T : GroupScheme (Spec (CommRingCat.of F))}
    (hT : IsSplitTorus T) (x : rationalPoints T) : IsSemisimpleSection x := by
  classical
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  have : Fintype I := Fintype.ofFinite I
  have h := (isSemisimpleSection_splitTorus I (rationalPoints.map e.hom x)).map e.inv
  have hx : rationalPoints.map e.inv (rationalPoints.map e.hom x) = x := by
    rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc,
      ← Grp.comp_hom_hom, e.hom_inv_id]
    rfl
  rwa [hx] at h

/-- Over an algebraically closed field, the image of a rational point of a maximal torus is
semisimple in every matrix representation. -/
theorem isSemisimpleSection_of_isMaximalTorus [IsAlgClosed F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {j : T.toGrp ⟶ G} (hj : IsMaximalTorus j) (t : rationalPoints T.toGrp) :
    IsSemisimpleSection (t ≫ j.hom.hom) :=
  (isSemisimpleSection_of_isSplitTorus
    (hj.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting) t).map j

end Langlands.TraceFormula.GeometricKernel
