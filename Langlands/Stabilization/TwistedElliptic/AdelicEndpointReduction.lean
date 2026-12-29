import Langlands.Stabilization.TwistedElliptic.KappaOrbitGeometry
import Langlands.Stabilization.TwistedElliptic.AdelicQuotientPoint
import Langlands.GroupScheme.HomogeneousQuotientFromEmbedding

/-! # A scheme-theoretic condition for properness of the adelic endpoint -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer HomogeneousQuotientFromEmbedding

universe u

/-- Realize the endpoint as a finite morphism from the homogeneous quotient
of the enlarged group. Invert the argument for the left coset convention. -/
def FiniteTwistedEndpointStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    ∀ (R : TorusResolution (stableι hG θ p)) (P : AdelicPair R),
      ∃ (Q : HomogeneousQuotient P.a) (f : Q.scheme ⟶ G.X),
        IsFinite f.left ∧
        ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ G.X),
          (x ≫ P.j.hom.hom)⁻¹ ≫ Q.projection ≫ f = AdelicCoset.twistedConjugate θ p x

/-- Pass from the finite scheme morphism to properness for the measured coset topology. -/
def AdelicEndpointReductionStatement : Prop :=
  FiniteTwistedEndpointStatement.{u} → AdelicEndpointProperStatement.{u}

end Langlands.Stabilization.TwistedElliptic
