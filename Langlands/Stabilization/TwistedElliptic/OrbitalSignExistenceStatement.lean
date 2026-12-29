import Langlands.Stabilization.TwistedElliptic.OrbitalSign

/-! # Existence and invariance of orbital signs -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer GaloisPointComparison OrbitalSign

universe u

/-- The existence, uniqueness and translation clauses of `OrbitalSignStatement`, with
no prescribed value at the rational point. -/
def OrbitalSignExistenceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    (∃! e, HasSign θ (adelicPoint p) e) ∧
    ∀ (c : AdelicCoset (stableι hG θ p)) (δ : AdelicGroupPoints F G), c.HasEndpoint θ p δ →
      (∃! e, HasSign θ δ e) ∧
      ∀ (g : AdelicGroupPoints F G) (c' : AdelicCoset (stableι hG θ p))
        (δ' : AdelicGroupPoints F G), c.IsTranslate g c' → c'.HasEndpoint θ p δ' →
          value θ δ = value θ δ'

end Langlands.Stabilization.TwistedElliptic
