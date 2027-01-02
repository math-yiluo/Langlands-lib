import Langlands.Stabilization.TwistedElliptic.TorusClassOrder

/-! # The ambient class order from a central extension -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- With simply connected derived group upstairs, the ambient class order
downstairs can be read from the map of the kernel into the cocenter. -/
def CentralAmbientPairStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {D B H : GroupScheme (Spec (CommRingCat.of F))}
    {K Q : CommGroupScheme (Spec (CommRingCat.of F))}
    (k : K.toGrp ⟶ B) (π : B ⟶ H) (i : D ⟶ B) (q : B ⟶ Q.toGrp),
    IsTorus K.toGrp → CentralSequence k π → IsConnectedReductive B →
    IsDerivedSubgroup i → IsSimplyConnected D → IsTorus Q.toGrp →
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q →
    ∀ [Smooth H.X.hom] [IsAffineHom H.X.hom] (R : TorusResolution (𝟙 H)),
    Nat.card R.AmbientClassH1 = Nat.card (TorusClassOrder.pair (k ≫ q)).H0

end Langlands.Stabilization.TwistedElliptic
