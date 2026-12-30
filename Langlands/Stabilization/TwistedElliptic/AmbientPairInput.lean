import Langlands.Stabilization.TwistedElliptic.RationalTransport

/-! # Geometric lifts of conjugation on the ambient pair -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

namespace TorusResolution

variable {F : Type u} [Field F] {A B A' B' : CommGroupScheme (Spec (CommRingCat.of F))}

/-- A geometric isomorphism of pairs, together with a lift of the Galois
 discrepancy on the second term through the target differential. -/
structure PairLift (f : A.toGrp ⟶ B.toGrp) (g : A'.toGrp ⟶ B'.toGrp) where
  a : overClosure A.toGrp ≅ overClosure A'.toGrp
  b : overClosure B.toGrp ≅ overClosure B'.toGrp
  square : ∀ x, atGeom b.hom (onPoints f x) = onPoints g (atGeom a.hom x)
  Z : Gal F → (overClosure B.toGrp ⟶ overClosure A'.toGrp)
  lc : IsLocallyConstant Z
  defect : ∀ σ y, σ • atGeom b.hom y = atGeom b.hom (σ • y) * onPoints g (atGeom (Z σ) (σ • y))
  bounded : ∃ n : ℕ, 0 < n ∧ ∀ x : Geom A'.toGrp, onPoints g x = 1 → x ^ n = 1

end TorusResolution

open TorusResolution

/-- Every geometric conjugation between the ambient tori of two resolutions
of subgroups of the same group lifts to the two-term complexes. -/
def AmbientPairLiftStatement : Prop :=
  ∀ {F : Type u} [Field F] {I J G : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] [Smooth J.X.hom] [IsAffineHom J.X.hom]
    {i : I ⟶ G} {j : J ⟶ G} (R : TorusResolution i) (S : TorusResolution j)
    (g : Geom G) (b : overClosure R.T.toGrp ≅ overClosure S.T.toGrp),
    (∀ x, onPoints S.t (atGeom b.hom x) = g * onPoints R.t x * g⁻¹) →
      ∃ M : PairLift R.r S.r, M.b = b

end Langlands.Stabilization.TwistedElliptic
