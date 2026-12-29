import Langlands.Stabilization.TwistedElliptic.EllipticIndex

/-! # Anisotropic choices in a stable centralizer and their rational cocharacters -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

universe u

/-- A quasi-semisimple point over a number field admits a torus resolution
with anisotropic `Ssc`. At an elliptic point, all rational cocharacters in
the toral subgroup of any such resolution are central in the ambient group. -/
def AnisotropicResolutionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    (∃ R : TorusResolution (stableι hG θ p), IsAnisotropic R.Ssc.toGrp) ∧
    (IsElliptic hG θ p → ∀ R : TorusResolution (stableι hG θ p),
      IsAnisotropic R.Ssc.toGrp → ∀ χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G,
        SubgroupFunctor.range χ ≤ R.S → IsCentral χ)

end Langlands.Stabilization.TwistedElliptic
