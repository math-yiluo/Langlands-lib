import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylPoints
import Langlands.Stabilization.TwistedElliptic.CorrectionPoints
import Langlands.Stabilization.TwistedElliptic.InducedBijective
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # Morphisms realizing Galois conjugates of the correction data -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme Centralizer GaloisH1 Adelic

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {F : Type u} [Field F] {G H K I J : GroupScheme (Spec (CommRingCat.of F))}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

theorem atGeom_mul [IsCommMonObj H.X] (f g : overClosure G ⟶ overClosure H)
    (x : Geom G) : atGeom (f * g) x = atGeom f x * atGeom g x := by
  unfold atGeom
  rw [← map_mul]
  apply congrArg (geomEquiv H)
  change _ ≫ (f.hom.hom * g.hom.hom) = _
  rw [MonObj.comp_mul]
  rfl

theorem atGeom_div [IsCommMonObj H.X] (f g : overClosure G ⟶ overClosure H)
    (x : Geom G) : atGeom (f / g) x = atGeom f x / atGeom g x := by
  unfold atGeom
  rw [← map_div]
  apply congrArg (geomEquiv H)
  change _ ≫ (f.hom.hom / g.hom.hom) = _
  rw [GrpObj.comp_div]
  rfl

section Wide
variable [NumberField F]

theorem atWide_baseChange (f : G ⟶ H) (x : WidePoints G) :
    atWide ((bc).map f) x = wideMap f x := by
  unfold atWide
  rw [Lie.affineBaseChangeEquiv_target, MulEquiv.apply_symm_apply]
  rfl

theorem atWide_mul [IsCommMonObj H.X] (f g : overClosure G ⟶ overClosure H)
    (x : WidePoints G) : atWide (f * g) x = atWide f x * atWide g x := by
  unfold atWide
  rw [← map_mul]
  apply congrArg (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (GeomAdeles F))
  exact MonObj.comp_mul _ f.hom.hom g.hom.hom

theorem atWide_div [IsCommMonObj H.X] (f g : overClosure G ⟶ overClosure H)
    (x : WidePoints G) : atWide (f / g) x = atWide f x / atWide g x := by
  unfold atWide
  rw [← map_div]
  apply congrArg (Lie.affineBaseChangeEquiv F (AlgebraicClosure F) H (GeomAdeles F))
  exact GrpObj.comp_div _ f.hom.hom g.hom.hom

end Wide

variable [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
  {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}
  {e : Geom G → Geom H} {A : R.Alignment S e} (B : A.Correction)

namespace Alignment.Correction

def twistT (σ : Gal F) : overClosure R.T.toGrp ⟶ overClosure S.T.toGrp :=
  A.t.hom * (((B.Z σ ≫ (bc).map S.f) * ((bc).map R.v ≫ B.V σ)) ≫ (bc).map S.r)

def twistC (σ : Gal F) : overClosure R.V.toGrp ⟶ overClosure S.V.toGrp :=
  A.c.hom * (B.V σ ≫ (bc).map S.r ≫ (bc).map S.v)

def twistV (σ τ : Gal F) : overClosure R.V.toGrp ⟶ overClosure S.Tsc.toGrp :=
  (B.W σ τ ≫ (bc).map S.f) * B.V (σ * τ) / B.V σ

theorem lcTwistT : IsLocallyConstant B.twistT :=
  (B.lcZ.prodMk B.lcV).comp fun p =>
    A.t.hom * (((p.1 ≫ (bc).map S.f) * ((bc).map R.v ≫ p.2)) ≫ (bc).map S.r)

theorem lcTwistC : IsLocallyConstant B.twistC :=
  B.lcV.comp fun f => A.c.hom * (f ≫ (bc).map S.r ≫ (bc).map S.v)

theorem lcTwistV : IsLocallyConstant fun p : Gal F × Gal F => B.twistV p.1 p.2 :=
  ((B.lcW.comp fun f => f ≫ (bc).map S.f).mul
    (B.lcV.comp_continuous (continuous_fst.mul continuous_snd))).div
      (B.lcV.comp_continuous continuous_fst)

theorem twistT_apply (σ : Gal F) (x : Geom R.T.toGrp) :
    atGeom (B.twistT σ) (σ • x) = σ • geomIso A.t x := by
  rw [B.actT]
  simp only [twistT, atGeom_mul, WeylPoints.atGeom_comp',
    ← WeylPoints.onPoints_eq_atGeom, onPoints_smul]
  rfl

theorem twistC_apply (σ : Gal F) (x : Geom R.V.toGrp) :
    atGeom (B.twistC σ) (σ • x) = σ • geomIso A.c x := by
  rw [B.actC]
  simp only [twistC, atGeom_mul, WeylPoints.atGeom_comp', ← WeylPoints.onPoints_eq_atGeom]
  rfl

theorem twistV_apply (σ τ : Gal F) (x : Geom R.V.toGrp) :
    atGeom (B.twistV σ τ) ((σ * τ) • x) = σ • atGeom (B.V τ) (τ • x) := by
  simp only [twistV, atGeom_div, atGeom_mul, WeylPoints.atGeom_comp',
    ← WeylPoints.onPoints_eq_atGeom, B.second,
    div_mul_cancel, mul_div_cancel_right]

end Alignment.Correction

end Langlands.Stabilization.TwistedElliptic.TorusResolution
