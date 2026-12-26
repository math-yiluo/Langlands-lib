import Langlands.Stabilization.TwistedElliptic.AdelicCosets

/-! # The twisted endpoint of an adelic coset of the stable centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Centralizer

universe u

/-- Every adelic point of the homogeneous space of the stable centralizer has a unique
twisted endpoint `x⁻¹ p θ(x)`. -/
def AdelicEndpointStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)
    (c : AdelicCoset (stableι hG θ p)), ∃! δ, c.HasEndpoint θ p δ

end Langlands.Stabilization.TwistedElliptic
