import Langlands.Stabilization.TwistedElliptic.SpecialPrenorm

/-! # Stable comparison on the locus admitting special prenorms -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Centralizer

universe u

/-- Transport preserves a specified special prenorm point. Comparison for
any two specified special prenorms implies the existential comparison with
an existence condition at just the first point. For the full conclusion
at one point it remains to exhibit a quasi-split representative. -/
def SpecialPrenormComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (L : QuasiSplitChart F)
    (D : TwistedInnerForm θ L),
    (∀ p s : rationalPoints G, StablyConjugate hG θ p s →
      ∀ q : Geom L.group, D.SpecialPrenorm p q → D.SpecialPrenorm s q) ∧
    (∀ (p s : rationalPoints G) (q r : Geom L.group),
      D.SpecialPrenorm p q → D.SpecialPrenorm s r →
      (StablyConjugate hG θ p s ↔ D.StablyConjugateSpecial q r)) ∧
    (∀ p s : rationalPoints G, IsQuasiSemisimple θ p → IsQuasiSemisimple θ s →
      (D.HaveEquivalentSpecialPrenorms p s ↔
        StablyConjugate hG θ p s ∧ ∃ q : Geom L.group, D.SpecialPrenorm p q)) ∧
    ∀ p : rationalPoints G, D.SpecialPrenormConclusion hG p ↔
      ∃ q : Geom L.group, D.SpecialPrenorm p q ∧ L.QuasiSplitI q

end Langlands.Stabilization.TwistedElliptic
