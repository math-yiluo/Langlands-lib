import Langlands.Stabilization.TwistedElliptic.ToralFactorTransfer

/-! # Extending the correction to the full ambient torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme Adelic

universe u

/-- For an induced comparison the correction `Z` on the ambient torus,
with the Galois action on its input, induces an extension of `U` to classes. -/
def ToralCorrectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {G H I J : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    {i : I ⟶ G} {j : J ⟶ H} {R : TorusResolution i} {S : TorusResolution j}
    {e : Geom G → Geom H} (A : R.Alignment S e) (B : A.Correction)
    (φ : R.tori.classes.Transport S.tori.classes), A.Induces B φ →
    ∃ K : φ.ToralExtension (classAction R.T) (classMap R.r) (classMap R.v),
      ∀ σ x, K.Z σ (proj R.T x) = proj S.Ssc (atWide (B.Z σ) (action R.T.toGrp σ x))

end Langlands.Stabilization.TwistedElliptic.TorusResolution
