import Langlands.Stabilization.TwistedElliptic.EllipticIndex

/-! # Resolutions adapted to elliptic points -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer Endoscopy.SimultaneousTransfer

universe u

/-- For an elliptic point one can resolve the stable centralizer using a
geometrically preserved Borel pair. The toral subgroup is the full fixed
subgroup of the ambient maximal torus, and the tori above it in the
simply connected cover of the derived group are anisotropic. -/
def EllipticResolutionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsElliptic hG θ p →
    ∃ R : TorusResolution (stableι hG θ p),
      IsAnisotropic R.Ssc.toGrp ∧
      (let b := GroupScheme.baseChange (toAlgebraicClosure F)
       let a := b.map (adjointAt θ p).hom
       ∃ (B : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))) (i : B ⟶ b.obj G),
         IsBorelPair (T := (CommGroupScheme.baseChange (toAlgebraicClosure F)).obj R.T)
           i (b.map R.t) ∧
         SubgroupFunctor.range (i ≫ a) = SubgroupFunctor.range i ∧
         SubgroupFunctor.range (b.map R.t ≫ a) = SubgroupFunctor.range (b.map R.t)) ∧
      R.S = SubgroupFunctor.range R.t ⊓ endomorphismFixedSubgroup (adjointAt θ p).hom ∧
      ∀ (K : CommGroupScheme (Spec (CommRingCat.of F))) (j : K.toGrp ⟶ R.Tsc.toGrp),
        IsTorus K.toGrp → IsClosedSubgroup j →
        SubgroupFunctor.range (j ≫ R.r ≫ R.t) ≤ R.S → IsAnisotropic K.toGrp

end Langlands.Stabilization.TwistedElliptic
