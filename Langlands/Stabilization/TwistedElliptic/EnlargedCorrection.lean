import Langlands.Stabilization.TwistedElliptic.ToralCorrection
import Langlands.Stabilization.TwistedElliptic.AlignedPoints

/-! # Correction maps on a centrally enlarged torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme Adelic Centralizer GaloisH1

universe u

/-- The first correction extends across an auxiliary central torus, ignoring
its contribution to a geometric point. On classes it extends the transport's
first homotopy and satisfies the second homotopy formula. -/
def EnlargedCorrectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {G H I J : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}
    {e : Geom G → Geom H} (A : R.Alignment S e) (B : A.Correction)
    (φ : R.tori.classes.Transport S.tori.classes), A.Induces B φ →
    ∀ P : AdelicPair R,
    ∃ (Z : Gal F → (overClosure P.T.toGrp ⟶ overClosure S.Ssc.toGrp))
      (K : φ.ToralExtension (classAction P.T) (classMap (R.r ≫ P.incl)) (classMap P.v)),
      IsLocallyConstant Z ∧
      (∀ σ t x, P.HasPart (onPoints P.t t) (onPoints R.t x) → atGeom (Z σ) t = atGeom (B.Z σ) x) ∧
      ∀ σ t, K.Z σ (proj P.T t) = proj S.Ssc (atWide (Z σ) (action P.T.toGrp σ t))

end Langlands.Stabilization.TwistedElliptic.TorusResolution
