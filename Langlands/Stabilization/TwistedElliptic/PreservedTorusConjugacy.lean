import Langlands.Stabilization.TwistedElliptic.RationalTransport

/-! # Simultaneous comparison of the torus inclusions and their twisted actions -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 TorusResolution Endoscopy.SimultaneousTransfer

universe u

/-- For a common twist and two rational points, one geometric conjugation
identifies the tori of the respective preserved Borel pairs and
intertwines the two actions on the tori. -/
def PreservedTorusConjugacyStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G → ∀ (θ : G ≅ G) (p q : rationalPoints G)
      {T U : CommGroupScheme (Spec (CommRingCat.of F))} {t : T.toGrp ⟶ G} {s : U.toGrp ⟶ G},
    IsMaximalTorus t → IsMaximalTorus s →
    (let f := toAlgebraicClosure F
     let bc := GroupScheme.baseChange f
     let a := bc.map (adjointAt θ p).hom
     ∃ (B : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))) (i : B ⟶ bc.obj G),
       IsBorelPair (T := (CommGroupScheme.baseChange f).obj T) i (bc.map t) ∧
       SubgroupFunctor.range (i ≫ a) = SubgroupFunctor.range i ∧
       SubgroupFunctor.range (bc.map t ≫ a) = SubgroupFunctor.range (bc.map t)) →
    (let f := toAlgebraicClosure F
     let bc := GroupScheme.baseChange f
     let a := bc.map (adjointAt θ q).hom
     ∃ (B : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))) (i : B ⟶ bc.obj G),
       IsBorelPair (T := (CommGroupScheme.baseChange f).obj U) i (bc.map s) ∧
       SubgroupFunctor.range (i ≫ a) = SubgroupFunctor.range i ∧
       SubgroupFunctor.range (bc.map s ≫ a) = SubgroupFunctor.range (bc.map s)) →
    ∃ (g : Geom G) (b : overClosure T.toGrp ≅ overClosure U.toGrp),
      (∀ x : Geom T.toGrp, onPoints s (atGeom b.hom x) = g * onPoints t x * g⁻¹) ∧
      ∀ x : Geom T.toGrp,
        onPoints (adjointAt θ q).hom (onPoints s (atGeom b.hom x)) =
          g * onPoints (adjointAt θ p).hom (onPoints t x) * g⁻¹

end Langlands.Stabilization.TwistedElliptic
