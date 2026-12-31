import Langlands.Stabilization.TwistedElliptic.EndoscopicPair
import Langlands.GroupScheme.Torus.Induced

/-! # The obstruction to simultaneous toral correction -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- The toral parts of `I` and `Z(J)` are Galois stable. The discrepancy
modulo their product measures whether one torus translation can give an
identification. An induced quotient with kernel in that product suffices. -/
def ToralObstructionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
    (X : SpecialData D) (Y : EndoscopicTorus L) (d : Geom L.group),
    let r := (geomChart L.twist).conj d X.point
    let S := (L.I r).comap Y.incl
    let C := (L.centerJ r).comap Y.incl
    r ∈ Y.incl.range → (∀ σ : Gal F, d⁻¹ * (σ • d) ∈ Y.incl.range) →
    (∀ (σ : Gal F) (x : Y.Points), (σ • x ∈ S ↔ x ∈ S) ∧ (σ • x ∈ C ↔ x ∈ C)) ∧
    ∃ u : Gal F → Y.Points, IsLocallyConstant u ∧
      (∀ σ, Y.incl (u σ) = d⁻¹ * (σ • d)) ∧ (∀ σ τ, u (σ * τ) = u σ * (σ • u τ)) ∧
      (∀ t : Y.Points,
        D.Identifies X.point ((geomChart L.twist).conj (d * Y.incl t) X.point) (d * Y.incl t) ↔
          ∀ σ, u σ * (σ • t) * t⁻¹ ∈ S ⊔ C) ∧
      ∀ (Z : CommGroupScheme (Spec (CommRingCat.of F))), IsInducedTorus Z →
        ∀ p : Y.Points →* Geom Z.toGrp, Function.Surjective p →
        (∀ (σ : Gal F) x, p (σ • x) = σ • p x) → p.ker ≤ S ⊔ C →
        ∃ t : Y.Points, D.Identifies X.point
          ((geomChart L.twist).conj (d * Y.incl t) X.point) (d * Y.incl t)

end Langlands.Stabilization.TwistedElliptic
