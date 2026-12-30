import Langlands.Stabilization.TwistedElliptic.RationalTransport
import Langlands.Stabilization.TwistedElliptic.EllipticIndex
import Langlands.GroupScheme.EndomorphismFixedSubgroup

/-! # An index comparison criterion for two ambient tori -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

namespace TorusResolution

variable {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- The geometric and anisotropy conditions used to build the projection. -/
def HasFixedData (α : G ≅ G) : Prop :=
  (∃ (B : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))) (b : B ⟶ overClosure G),
    IsBorelPair (T := (CommGroupScheme.baseChange (toAlgebraicClosure F)).obj R.T) b ((bc).map R.t) ∧
    SubgroupFunctor.range (b ≫ (bc).map α.hom) = SubgroupFunctor.range b ∧
    SubgroupFunctor.range ((bc).map R.t ≫ (bc).map α.hom) = SubgroupFunctor.range ((bc).map R.t)) ∧
  R.S = SubgroupFunctor.range R.t ⊓ endomorphismFixedSubgroup α.hom ∧
  ∀ (K : CommGroupScheme (Spec (CommRingCat.of F))) (k : K.toGrp ⟶ R.Tsc.toGrp),
    IsTorus K.toGrp → IsClosedSubgroup k → SubgroupFunctor.range (k ≫ R.r ≫ R.t) ≤ R.S →
      IsAnisotropic K.toGrp

end TorusResolution

open TorusResolution

/-- Geometric conjugation of the ambient tori intertwining the restricted
actions suffices for the comparison of the indices. -/
def ResolutionConjugacyStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {I G J : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    {i : I ⟶ G} {j : J ⟶ G} {R : TorusResolution i} {S : TorusResolution j} {α β : G ≅ G},
    R.HasFixedData α → S.HasFixedData β →
    IsAnisotropic R.Ssc.toGrp → IsAnisotropic S.Ssc.toGrp →
    ∀ (g : Geom G) (b : overClosure R.T.toGrp ≅ overClosure S.T.toGrp),
      (∀ x, onPoints S.t (atGeom b.hom x) = g * onPoints R.t x * g⁻¹) →
      (∀ x, onPoints β.hom (onPoints S.t (atGeom b.hom x)) =
        g * onPoints α.hom (onPoints R.t x) * g⁻¹) → R.d = S.d

end Langlands.Stabilization.TwistedElliptic
