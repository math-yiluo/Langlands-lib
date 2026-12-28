import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison
import Langlands.Stabilization.TwistedElliptic.SpecialCentralDescent

/-! # Ellipticity is invariant under identification of special points -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer GaloisH1 InnerFormTransport EllipticTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q r y : Geom L.group}

local notation "B" => GroupScheme.baseChange (toAlgebraicClosure F)

omit [NumberField F] in
private theorem transport_points {A I J : GroupScheme (Spec (CommRingCat.of F))}
    {a : A ⟶ I} {b : A ⟶ J} {e : overClosure I ≅ overClosure J}
    (he : (B).map b = (B).map a ≫ e.hom) (x : Geom A) :
    onPoints b x = geomIso e (onPoints a x) := by
  rw [← InnerComparison.atGeom_comp_iso, ← he]
  obtain ⟨t, rfl⟩ := (geomEquiv A).surjective x
  simp only [TorusResolution.atGeom, MulEquiv.symm_apply_apply]
  exact (GaloisPointComparison.baseChangeCoeffEquiv_map F (AlgebraicClosure F) b t).symm

/-- The transported split torus has the very same homomorphism into the
ambient group, because that homomorphism is central. -/
theorem TwistedInnerForm.Identifies.elliptic (h : D.Identifies q r y)
    (M : StableModel L q) (N : StableModel L r) (hm : M.Elliptic) : N.Elliptic := by
  obtain ⟨A, a, ha, ht⟩ := hm
  obtain ⟨e, he, hc⟩ := (h.innerComparison M N).subgroupIso M.closed N
  obtain ⟨b, hb, he'⟩ := InnerComparison.splitComponent e hc ha
  have : IsAffineHom L.group.X.hom := L.quasiSplit.isConnectedReductive.isAffineHom
  have : IsAffineHom A.toGrp.X.hom := ha.1.1.1.isAffineHom
  have : Smooth A.toGrp.X.hom := ha.1.1.1.smooth
  have hz : IsCentral (a ≫ M.i) :=
    (isCentral_iff_range_le_center _).mpr
      (ht.2.1.trans (show twistedCenter L.twist ≤ center L.group from fun _ _ hy => hy.1))
  have hcomp : b ≫ N.i = a ≫ M.i := by
    apply hom_ext_geom
    intro x
    rw [onPoints_comp, transport_points he', InnerComparison.square he, geomIso_innerIso,
      inv_inv, ← onPoints_comp, ← (central_commute hz x y⁻¹).eq, mul_assoc, inv_mul_cancel,
      mul_one]
  exact ⟨A, b, hb, hcomp.symm ▸ ht⟩

theorem specialElliptic : SpecialEllipticStatement.{u} := by
  intro F _ _ G _ θ L D X Y y h
  exact ⟨h.elliptic X.model Y.model, h.symm.elliptic Y.model X.model⟩

end Langlands.Stabilization.TwistedElliptic
