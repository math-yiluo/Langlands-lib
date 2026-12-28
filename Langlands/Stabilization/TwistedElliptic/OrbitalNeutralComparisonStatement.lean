import Langlands.Stabilization.TwistedElliptic.AdelicEndpointLocalStatement

/-! # Diagonal and translation comparisons for neutral twisted centralizers -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global OrbitalSign

universe u

/-- At the diagonal point the neutral twisted centralizer commutes with completion.
Right translation of a coset preserves the isomorphism class of the neutral twisted
centralizer of its endpoint at each finite and real place. The latter comparison
only requires the two endpoints to exist. -/
def OrbitalNeutralComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    NeutralBaseChange hG θ p ∧
      ∀ {I : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
        (c : AdelicCoset i) (δ : AdelicGroupPoints F G), c.HasEndpoint θ p δ →
        ∀ (g : AdelicGroupPoints F G) (c' : AdelicCoset i) (δ' : AdelicGroupPoints F G),
          c.IsTranslate g c' → c'.HasEndpoint θ p δ' →
            (∀ v, FiniteNeutralIso hG θ δ δ' v) ∧ ∀ w, RealNeutralIso hG θ δ δ' w

end Langlands.Stabilization.TwistedElliptic
