import Langlands.Stabilization.StandardModel.MatrixSemisimpleTorus
import Langlands.Stabilization.StandardModel.MatrixTorusConjugacyProof
import Langlands.Stabilization.Geometric.Descent.GeometricTorus
import Langlands.GroupScheme.Torus.MaximalAmbient

/-! # Semisimple matrices in maximal tori of connected algebraic subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter

set_option autoImplicit false

namespace MatrixClosure

variable {n : ℕ} {G : Subgroup (ComplexGL n)}

/-- The matrices of the complex points of a maximal torus of the closure scheme
of a Zariski-closed group form a maximal matrix torus of that group. -/
theorem isMaximalMatrixTorus_pointsSubgroup (hG : Algebraic G)
    {T : CommGroupScheme (Spec (CommRingCat.of ℂ))} {t : T.toGrp ⟶ scheme G}
    (ht : IsMaximalTorus t) : IsMaximalMatrixTorus G (pointsSubgroup (t ≫ incl G)) := by
  refine ⟨isMatrixTorus_pointsSubgroup ht.1 _, ?_, ?_⟩
  · intro g hg
    obtain ⟨y, rfl⟩ := (mem_pointsSubgroup _).mp hg
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact pointMap_mem hG (y ≫ t.hom.hom)
  intro U hU hTU hUG
  -- The closure of U embeds in the closure of G.
  have := (isClosedSubgroup_incl G).mono_overHom
  have := (isClosedSubgroup_incl U).mono_overHom
  obtain ⟨j, hj⟩ := SubgroupFunctor.exists_factor_of_range_le (range_incl_mono hUG)
  have hjc : IsClosedSubgroup j := IsClosedSubgroup.of_comp (isClosedSubgroup_incl G)
    (by rw [hj]; exact isClosedSubgroup_incl U)
  -- Containment on points gives a factorization of t through this closed subgroup.
  have := IsTorus.smooth ht.1
  have : IsReduced T.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      ℂ T.toGrp.X.left T.toGrp.X.hom
  have hr : (SubgroupFunctor.range (t ≫ incl G)).carrier base ≤
      (SubgroupFunctor.range (incl U)).carrier base := by
    intro x hx
    rw [mem_range_incl_iff]
    exact le_closure U (hTU (show ratMat n x ∈ pointsSubgroup (t ≫ incl G) from ⟨x, hx, rfl⟩))
  obtain ⟨f, hf⟩ := SubgroupFunctor.exists_factor_of_algClosed_points (isClosedSubgroup_incl U) hr
  have hfj : f ≫ j = t := hom_ext_of_comp (incl G) (by rw [Category.assoc, hj, hf])
  -- A maximal torus in the torus given by the closure of U is the whole torus.
  have hfmax : IsMaximalTorus f := IsMaximalTorus.of_comp hjc (by rwa [hfj])
  have : IsIso f := hfmax.isIso_of_torus (IsSplitTorus.isTorus (isSplitTorus_scheme hU))
  have heq : SubgroupFunctor.range (t ≫ incl G) = SubgroupFunctor.range (incl U) := by
    rw [← hf]
    exact SubgroupFunctor.range_iso_comp (asIso f) (incl U)
  refine le_antisymm ?_ hTU
  intro g hg
  unfold pointsSubgroup
  rw [heq]
  exact (mem_pointsSubgroup_incl_iff U g).mpr (le_closure U hg)

end MatrixClosure

open MatrixClosure in
/-- A semisimple element of a connected complex algebraic matrix group belongs to
some maximal matrix torus of the group. -/
theorem matrixSemisimpleMaximalTorus : MatrixSemisimpleMaximalTorusStatement := by
  intro n G hG hconn g hg hsem
  obtain ⟨x, rfl⟩ := exists_pointMap_eq hG hg
  have : ConnectedSpace (scheme G).X.left := connectedSpace_scheme hconn
  have hmat : MatrixRepresentation.rationalMatrix (incl G) x = pointMap G x := by
    simpa only [MatrixRepresentation.restrict, MatrixRepresentation.standard,
      Category.comp_id, pointMap_apply, ratMat] using
      MatrixRepresentation.rationalMatrix_restrict
        (MatrixRepresentation.standard (Fin n) (CommRingCat.of ℂ)) (incl G) x
  rw [← hmat] at hsem
  have hs := Geometric.semisimple_of_closed_matrix (incl G) (isClosedSubgroup_incl G) x hsem
  obtain ⟨T, t, y, ht, hy⟩ := semisimplePointMaximalTorus ℂ (scheme G) x hs
  refine ⟨_, isMaximalMatrixTorus_pointsSubgroup hG ht, (mem_pointsSubgroup _).mpr ⟨y, ?_⟩⟩
  rw [Grp.comp_hom_hom, ← Category.assoc, hy, pointMap_apply]

end Langlands.Stabilization.StandardModel
