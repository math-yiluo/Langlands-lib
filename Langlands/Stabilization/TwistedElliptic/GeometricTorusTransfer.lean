import Langlands.Stabilization.TwistedElliptic.RationalTransport

/-! # Rationalizing a geometric maximal torus embedding -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme TorusResolution

universe u

/-- A geometric maximal torus embedding in a quasi-split group whose
Galois discrepancies are given by conjugation can be rationalized. -/
def GeometricTorusTransferStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {H : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}, IsQuasiSplit H → IsTorus T.toGrp →
    ∀ (j : overClosure T.toGrp ⟶ overClosure H),
    IsMaximalTorus (T := (CommGroupScheme.baseChange (toAlgebraicClosure F)).obj T) j →
    ∀ u : Gal F → Geom H,
    (∀ (σ : Gal F) (s : Geom T.toGrp),
      atGeom j (σ • s) = u σ * (σ • atGeom j s) * (u σ)⁻¹) →
    ∃ x : Geom H, ∀ σ : Gal F, ∃ s : Geom T.toGrp, u σ * (σ • x)⁻¹ * x = atGeom j s

end Langlands.Stabilization.TwistedElliptic
