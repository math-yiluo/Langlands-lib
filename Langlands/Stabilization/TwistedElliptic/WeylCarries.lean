import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylAmbient
import Langlands.Stabilization.TwistedElliptic.AdmissibleTripleReduction
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.Dynamic.NormalizedLimits

/-! # Transport of twist-fixed cocharacters by the endoscopic Weyl action -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.WeylRestriction

open GroupScheme GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {L : QuasiSplitChart F} {S : EndoscopicTorus L}
  {H G : GroupScheme (Spec (CommRingCat.of F))}

theorem point (j : H ⟶ G) (y : rationalPoints (overClosure H)) :
    geomEquiv G (y ≫ ((GroupScheme.baseChange (toAlgebraicClosure F)).map j).hom.hom) =
      onPoints j (geomEquiv H y) :=
  GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) j y

private theorem point_iso (e : overClosure G ≅ overClosure G)
    (y : rationalPoints (overClosure G)) :
    geomEquiv G (y ≫ e.hom.hom.hom) = geomIso e (geomEquiv G y) := by
  simp only [geomIso, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

private theorem on_torus {u : rationalPoints (overClosure L.group)}
    (hu : u ∈ (SubgroupFunctor.range S.geomT).carrier (Over.mk (𝟙 _))) :
    geomEquiv L.group u ∈ S.incl.range := by
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hu
  exact ⟨geomEquiv S.R.T.toGrp y, (point S.R.t y).symm⟩

private theorem fixed_conjugate_point (hS : S.Geometric)
    {x : Geom L.group} {r : MulAut S.Target} (hx : S.Carries S x r)
    {u : Geom L.group} (hu : u ∈ S.incl.range) (hf : geomAut L.twist u = u) :
    geomAut L.twist (x * u * x⁻¹) = x * u * x⁻¹ := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, hb, hb', -⟩ := hx.1 a
  rw [hS.2.2.1, hf] at hb'
  rw [hb, ← hS.2.2.1, ← hb', hb]

set_option maxHeartbeats 1000000 in
/-- Transport of a cocharacter fixed by the twist is still fixed when the
 transporter intertwines both twist actions on torus points. -/
theorem fixed_conjugate (hS : S.Geometric)
    {x : Geom L.group} {r : MulAut S.Target} (hx : S.Carries S x r)
    (v : (Gm (Spec (CommRingCat.of (AlgebraicClosure F)))).toGrp ⟶ overClosure L.group)
    (hf : v ≫ L.twistClosure.hom = v)
    (hv : Dynamic.centralizer v = SubgroupFunctor.range S.geomT) :
    (v ≫ ((overClosure L.group).innerIso ((geomEquiv L.group).symm x)).hom) ≫
      L.twistClosure.hom = v ≫ ((overClosure L.group).innerIso ((geomEquiv L.group).symm x)).hom := by
  have := L.reductiveClosure.isAffineHom
  let A := Gm (Spec (CommRingCat.of (AlgebraicClosure F)))
  have : Smooth A.X.hom := (show IsSplitTorus A.toGrp from isSplitTorus_gm).smooth
  have : IsReduced A.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ A.X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro z
  have hle := Dynamic.range_le_centralizer v
  rw [hv] at hle
  have hu := on_torus (S := S) (u := z ≫ v.hom.hom)
    (hle _ (SubgroupFunctor.mem_range.mpr ⟨z, rfl⟩))
  have hfix : geomAut L.twist (geomEquiv L.group (z ≫ v.hom.hom)) =
      geomEquiv L.group (z ≫ v.hom.hom) := by
    rw [geomAut, ← point_iso, Category.assoc, ← Grp.comp_hom_hom, hf]
  apply (geomEquiv L.group).injective
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  rw [point_iso L.twistClosure, point_iso, InnerFormTransport.geomIso_innerIso]
  exact fixed_conjugate_point hS hx hu hfix

/-- Right multiplication by a source torus point leaves the induced action unchanged. -/
theorem replace_point {x : Geom L.group} {r : MulAut S.Target} (hx : S.Carries S x r)
    (y : rationalPoints (overClosure L.group))
    (hy : y⁻¹ * (geomEquiv L.group).symm x ∈
      (SubgroupFunctor.range S.geomT).carrier (Over.mk (𝟙 _))) :
    S.Carries S (geomEquiv L.group y) r := by
  have h := on_torus (S := S) hy
  rw [map_mul, map_inv, MulEquiv.apply_symm_apply] at h
  obtain ⟨a, ha⟩ := h
  have h' := hx.symm.incl_mul a
  rw [ha, mul_inv_cancel_right] at h'
  exact (by simpa only [inv_inv, MulEquiv.symm_symm] using h'.symm)

end Langlands.Stabilization.TwistedElliptic.WeylRestriction
