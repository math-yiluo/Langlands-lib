import Langlands.Stabilization.TwistedElliptic.EndoscopicPair

/-! # Two annihilators of the toral obstruction -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The order of the discrepancy class modulo the toral parts of `I` and
`Z(J)` divides the size of its set of cocycle values and every common
twist period of these values. Coprimality gives an identifying translation. -/
def ToralObstructionOrderStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
    (X : SpecialData D) (Y : EndoscopicTorus L) (d : Geom L.group),
    let r := (geomChart L.twist).conj d X.point
    let H := (L.I r).comap Y.incl ⊔ (L.centerJ r).comap Y.incl
    r ∈ Y.incl.range → ∀ u : Gal F → Y.Points, (∀ σ, Y.incl (u σ) = d⁻¹ * (σ • d)) →
    let n := Nat.card (Set.range u)
    (Set.range u).Finite ∧ (∃ b : Y.Points, ∀ σ, u σ ^ n * (σ • b) * b⁻¹ = 1) ∧
    ∀ m : ℕ, (∀ σ, Y.twist^[m] (u σ) = u σ) →
      (∃ a : Y.Points, ∀ σ, u σ ^ m * (σ • a) * a⁻¹ ∈ H) ∧
      (Nat.Coprime m n → ∃ t : Y.Points, D.Identifies X.point
        ((geomChart L.twist).conj (d * Y.incl t) X.point) (d * Y.incl t))

end Langlands.Stabilization.TwistedElliptic
