import Langlands.Stabilization.TwistedElliptic.EndoscopicPair

/-! # Rational conorms after geometric transport -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- A geometric transporter of a special point with toral discrepancies
produces toral descent, hence a rational conorm. The toral conjugators
can be chosen in prescribed cosets of the centre of the auxiliary group. -/
def ToralTransportDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} (D : TwistedInnerForm θ L)
    (q : Geom L.group), D.IsSpecialPoint q → ∀ (Y : EndoscopicTorus L) (x : Y.Points)
    (d : Geom L.group), Y.incl x = (geomChart L.twist).conj d q →
    (∀ σ : Gal F, d⁻¹ * (σ • d) ∈ Y.incl.range) →
    Y.ToralDescent D x ∧ Y.Rational D (Y.conorm x) ∧
      ∀ σ : Gal F, ∃ a : Y.Points,
        Y.incl a * (d⁻¹ * (σ • d))⁻¹ ∈ L.centerJ (Y.incl x) ∧
        σ • Y.incl x = D.z σ * (geomChart L.twist).conj (Y.incl a) (Y.incl x)

end Langlands.Stabilization.TwistedElliptic
