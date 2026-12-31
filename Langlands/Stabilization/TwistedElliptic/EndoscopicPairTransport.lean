import Langlands.Stabilization.TwistedElliptic.EndoscopicPair

/-! # Elliptic toral transport and the additional stable identification -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1

universe u

/-- Existence of an elliptic toral representative in this particular special class. -/
def SpecialData.HasIdentifiedTorus {F : Type u} [Field F] [NumberField F]
    {L : QuasiSplitChart F} {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {D : TwistedInnerForm θ L} (X : SpecialData D) : Prop :=
  ∃ (Y : EndoscopicTorus L) (r y : Geom L.group),
    Y.Elliptic ∧ D.Identifies X.point r y ∧ r ∈ Y.incl.range

/-- The unrestricted stable representative clause of `EndoscopicPairStatement`. -/
def EllipticTorusIdentificationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (L : QuasiSplitChart F)
    {G : GroupScheme (Spec (CommRingCat.of F))} (_hG : IsConnectedReductive G)
    {θ : G ≅ G} (D : TwistedInnerForm θ L) (X : SpecialData D),
    X.Elliptic → X.HasIdentifiedTorus

/-- Admissible models, geometry, elliptic geometric transport with both
Galois discrepancy conditions, and toral descent. Stable identification
by the transporter is asserted for commutative stable centralizer. -/
def EndoscopicPairTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (L : QuasiSplitChart F),
    (∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ L.group),
      L.Admissible t → ∃ Y : EndoscopicTorus L,
        SubgroupFunctor.range Y.R.t = SubgroupFunctor.range t) ∧
    (∀ Y : EndoscopicTorus L, Y.Geometric) ∧
    ∀ {G : GroupScheme (Spec (CommRingCat.of F))} (_hG : IsConnectedReductive G)
      {θ : G ≅ G} (D : TwistedInnerForm θ L) (X : SpecialData D),
      (X.Elliptic → ∃ (Y : EndoscopicTorus L) (d : Geom L.group) (x : Y.Points),
        Y.Elliptic ∧ Y.incl x = (geomChart L.twist).conj d X.point ∧
        (∀ σ : Gal F, d⁻¹ * (σ • d) ∈ Y.incl.range) ∧
        (∀ σ : Gal F, (σ • d) * d⁻¹ ∈ L.J X.point) ∧
        Y.ToralDescent D x ∧ Y.Rational D (Y.conorm x) ∧
        ((∀ a ∈ L.I X.point, ∀ b ∈ L.I X.point, a * b = b * a) →
          D.Identifies X.point (Y.incl x) d)) ∧
      ∀ (Y : EndoscopicTorus L) (x : Y.Points), Y.incl x = X.point → Y.ToralDescent D x

end Langlands.Stabilization.TwistedElliptic
