import Langlands.Stabilization.TwistedElliptic.ToralConjugation
import Langlands.Stabilization.TwistedElliptic.CorrectionConjugates

/-! # Computing a torus commutator on geometric adelic points -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.LiftedConjugation

open GroupScheme Adelic TorusResolution GaloisH1

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {F : Type u} [Field F] {T G D C : GroupScheme (Spec (CommRingCat.of F))}
  {d : D ⟶ G} {π : C ⟶ D}

local notation "b" => algebraBaseMap F (AlgebraicClosure F)
local notation "bc" => GroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))

private theorem projected_family (hT : IsConnectedReductive T) (hG : IsConnectedReductive G)
    (ρ : C ⟶ G) (a : overClosure T ⟶ overClosure G) (m : Geom C)
    (f : overClosure T ⟶ overClosure C) (h : ∀ t, atGeom a t * onPoints ρ m * (atGeom a t)⁻¹ =
      onPoints ρ (m * atGeom f t)) :
    let p := (overClosure C).constantPoint ((geomEquiv C).symm m) (overClosure T).X
    a.hom.hom * (p ≫ ((bc).map ρ).hom.hom) * a.hom.hom⁻¹ =
      (p * f.hom.hom) ≫ ((bc).map ρ).hom.hom := by
  have := hT.baseChange_toAlgebraicClosure.smooth
  have := hG.baseChange_toAlgebraicClosure.isAffineHom
  have : IsReduced (overClosure T).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ (overClosure T).X.hom
  intro p
  apply hom_ext_rationalPoints
  intro z
  have hz : z ≫ p = (geomEquiv C).symm m := by
    dsimp only [p]
    rw [constantPoint_naturality]
    exact Category.id_comp ((geomEquiv C).symm m)
  rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc z p, hz,
    ← Category.assoc z (p * f.hom.hom), MonObj.comp_mul, hz]
  apply (geomEquiv G).injective
  have he := h (geomEquiv T z)
  rw [WeylPoints.onPoints_eq_atGeom ρ, WeylPoints.onPoints_eq_atGeom ρ] at he
  simp only [atGeom, MulEquiv.symm_apply_apply, map_mul] at he
  rw [map_mul, map_mul, map_inv, MonObj.mul_comp, map_mul]
  exact he

variable [NumberField F]

/-- If a torus morphism gives the projected commutator, its value gives
the exact correction on the simply connected cover. -/
theorem of_commutator (hT : IsConnectedReductive T) (hc : IsSimplyConnectedDerivedCover d π)
    (a : overClosure T ⟶ overClosure G) (m : Geom C) (f : overClosure T ⟶ overClosure C)
    (h : ∀ t, atGeom a t * onPoints (π ≫ d) m * (atGeom a t)⁻¹ =
      onPoints (π ≫ d) (m * atGeom f t)) (t : WidePoints T) :
    LiftedConjugation (π ≫ d) (center G) (atWide a t) (diagonal C m)
      (diagonal C m * atWide f t) := by
  let X := (overClosure T).X
  let p := (overClosure C).constantPoint ((geomEquiv C).symm m) X
  let A := baseChangePointsEquiv b G X a.hom.hom
  let M := baseChangePointsEquiv b C X p
  let L := baseChangePointsEquiv b C X f.hom.hom
  obtain ⟨y, hy, htest⟩ := exists_family hc A M
  have he : y = M * L := by
    apply family_ext b hT.baseChange_toAlgebraicClosure hc
    · have hh := congrArg (baseChangePointsEquiv b G X)
        (projected_family hT hc.isConnectedReductive (π ≫ d) a m f h)
      dsimp only at hh
      rw [map_mul, map_mul, map_inv, baseChangePointsEquiv_comp,
        baseChangePointsEquiv_comp, map_mul] at hh
      exact hy.trans hh
    · let j := (Over.map b).map η[(overClosure T).X]
      have unit (B : GroupScheme (Spec (CommRingCat.of F))) (v : overClosure T ⟶ overClosure B) :
          j ≫ baseChangePointsEquiv b B X v.hom.hom = 1 := by
        rw [show j = (Over.map b).map η[(overClosure T).X] from rfl,
          ← baseChangePointsEquiv_naturality, IsMonHom.one_hom]
        exact map_one (baseChangePointsEquiv b B _)
      have hj := htest j 1 (by
        dsimp only [A]
        rw [unit, MonObj.one_comp, inv_one, mul_one]
        exact Subgroup.one_mem _)
      change j ≫ y = j ≫ (M * L)
      rw [hj, MonObj.comp_mul, show j ≫ L = 1 from unit C f, inv_one, one_mul]
  subst y
  let s := (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) T (GeomAdeles F)).symm t
  let u := (Lie.affineBaseTestIso F (AlgebraicClosure F) (GeomAdeles F)).inv ≫ (Over.map b).map s
  have eval (B : GroupScheme (Spec (CommRingCat.of F))) (v : overClosure T ⟶ overClosure B) :
      u ≫ baseChangePointsEquiv b B X v.hom.hom = atWide v t := by
    dsimp only [u]
    rw [Category.assoc, ← baseChangePointsEquiv_naturality]
    rfl
  have hm : u ≫ M = diagonal C m := by
    dsimp only [u, M, p]
    rw [Category.assoc, ← baseChangePointsEquiv_naturality, constantPoint_naturality]
    change wideConst ((geomEquiv C).symm m) = _
    rw [wideConst_eq_diagonal]
    exact congrArg (diagonal C) ((geomEquiv C).apply_symm_apply m)
  rw [← eval G a, ← hm, ← eval C f]
  obtain ⟨V, q, hf, hs, hl, z, k, hz, hk⟩ := connectedLift hc (u ≫ A)
  rw [← Grp.comp_hom_hom] at hk
  have hk' : (q ≫ u ≫ A) * (k ≫ (π ≫ d).hom.hom)⁻¹ ∈ (center G).carrier V := by
    rw [hk, mul_inv_cancel_right]
    exact hz
  refine ⟨V, q, k, hf, hs, hl, hk', ?_⟩
  rw [← MonObj.comp_mul, ← Category.assoc, ← Category.assoc q u M]
  exact htest (q ≫ u) k (by rw [Category.assoc]; exact hk')

end Langlands.Stabilization.TwistedElliptic.LiftedConjugation
