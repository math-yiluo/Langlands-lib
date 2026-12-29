import Langlands.Stabilization.TwistedElliptic.ToralCorrectionProof
import Langlands.Endoscopy.Rigid.TorusPointFactorization

/-! # Extending a torus map trivially on a second factor -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme GaloisH1 GaloisPointComparison

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {F : Type u} [Field F]

local notation "F̄" => AlgebraicClosure F
local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

private def coord (G : GroupScheme (Spec (CommRingCat.of F))) :
    (overClosure G).affinePoints (CommAlgCat.of F̄ F̄) ≃* Geom G :=
  (rationalCoeffEquiv F̄ (overClosure G)).symm.trans (geomEquiv G)

private theorem coord_map {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : overClosure G ⟶ overClosure H) (x : (overClosure G).affinePoints (CommAlgCat.of F̄ F̄)) :
    coord H ((overClosure G).affinePointsTarget f (CommAlgCat.of F̄ F̄) x) =
      atGeom f (coord G x) := by
  obtain ⟨a, rfl⟩ := (rationalCoeffEquiv F̄ (overClosure G)).surjective x
  rw [← rationalCoeffEquiv_map]
  simp only [coord, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, atGeom]

private theorem coord_base {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (x : (overClosure G).affinePoints (CommAlgCat.of F̄ F̄)) :
    coord H ((overClosure G).affinePointsTarget ((bc).map f) (CommAlgCat.of F̄ F̄) x) =
      onPoints f (coord G x) := by
  rw [coord_map, ← WeylPoints.onPoints_eq_atGeom]

private theorem eval_zero {G H : GroupScheme (Spec (CommRingCat.of F))} (x : Geom G) :
    atGeom (0 : overClosure G ⟶ overClosure H) x = 1 := by
  rw [atGeom, rationalPoints.map_apply, Grp.zero_hom, Mon.zero_hom, ← Hom.one_def,
    MonObj.comp_one, map_one]

/-- If two maps of tori cover the target on geometric points, a geometric
homomorphism of the first torus killing the overlap extends by one on the second. -/
theorem extend_of_point_kernel [CharZero F] {T Z U V : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T.toGrp) (hZ : IsTorus Z.toGrp) (hU : IsTorus U.toGrp) (hV : IsTorus V.toGrp)
    (l : T.toGrp ⟶ U.toGrp) (r : Z.toGrp ⟶ U.toGrp)
    (f : overClosure T.toGrp ⟶ overClosure V.toGrp)
    (onto : ∀ t : Geom U.toGrp, ∃ x y, onPoints l x * onPoints r y = t)
    (ker : ∀ x y, onPoints l x * onPoints r y = 1 → atGeom f x = 1) :
    ∃ g : overClosure U.toGrp ⟶ overClosure V.toGrp,
      (bc).map l ≫ g = f ∧ (bc).map r ≫ g = 0 := by
  let c := CommGroupScheme.baseChange (toAlgebraicClosure F)
  let a : c.obj T ⟶ c.obj U := Additive.ofMul ((bc).map l)
  let b : c.obj Z ⟶ c.obj U := Additive.ofMul ((bc).map r)
  let d : c.obj T ⟶ c.obj V := Additive.ofMul f
  let e : c.obj Z ⟶ c.obj V := Additive.ofMul (0 : overClosure Z.toGrp ⟶ overClosure V.toGrp)
  suffices ∃ m : c.obj U ⟶ c.obj V, a ≫ m = d ∧ b ≫ m = e by
    obtain ⟨m, hm, hm'⟩ := this
    exact ⟨CommGroupScheme.groupHom m, congrArg Additive.toMul hm, congrArg Additive.toMul hm'⟩
  apply Langlands.Endoscopy.Rigid.exists_hom_factor_of_points (K := F̄)
    (hT.baseChange (K := F̄)) (hZ.baseChange (K := F̄)) (hU.baseChange (K := F̄))
    (hV.baseChange (K := F̄)) a b d e
  · intro t
    obtain ⟨x, y, h⟩ := onto (coord U.toGrp t)
    refine ⟨(coord T.toGrp).symm x, (coord Z.toGrp).symm y, (coord U.toGrp).injective ?_⟩
    rw [map_mul]
    refine (congrArg₂ (· * ·) (coord_base l ((coord T.toGrp).symm x))
      (coord_base r ((coord Z.toGrp).symm y))).trans ?_
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, h]
  · intro x y h
    have hh : onPoints l (coord T.toGrp x) * onPoints r (coord Z.toGrp y) = 1 := by
      refine (congrArg₂ (· * ·) (coord_base l x).symm (coord_base r y).symm).trans ?_
      refine (map_mul (coord U.toGrp) _ _).symm.trans ?_
      exact (congrArg (coord U.toGrp) h).trans (map_one _)
    apply (coord V.toGrp).injective
    rw [map_mul, map_one]
    refine (congrArg₂ (· * ·) (coord_map f x)
      (coord_map (0 : overClosure Z.toGrp ⟶ overClosure V.toGrp) y)).trans ?_
    rw [ker _ _ hh, eval_zero, mul_one]

end Langlands.Stabilization.TwistedElliptic.TorusResolution
