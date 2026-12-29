import Langlands.Stabilization.TwistedElliptic.EndoscopicPair

/-! # A centralizer criterion for ellipticity after transport -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

/-- Transport into an admissible torus preserves the obstruction to noncentral
rational cocharacters when the conjugation of tori is defined over the base. -/
def EndoscopicTorusEllipticityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
    (M : StableModel L q) {S : CommGroupScheme (Spec (CommRingCat.of F))} (a : S.toGrp ⟶ M.I),
    IsTorus S.toGrp →
    (∀ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ L.group,
      SubgroupFunctor.range χ ≤ toralCentralizer M.i a → IsCentral χ) →
    ∀ (Y : EndoscopicTorus L) (y : Geom L.group),
      (geomChart L.twist).conj y q ∈ Y.incl.range →
      (∀ σ : Gal F, y⁻¹ * (σ • y) ∈ Y.incl.range) →
      (∀ t : Geom S.toGrp, y⁻¹ * onPoints (a ≫ M.i) t * y ∈ Y.incl.range) →
      Y.Elliptic

end Langlands.Stabilization.TwistedElliptic
