import Langlands.GroupScheme.ZExtension

/-! # Central isogenies factoring through a z-extension -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic.HasseFinite

open GroupScheme

/-- Every z-extension admits a homomorphism from a group whose composite to
its target is a central isogeny. -/
def ZExtensionFactorizationStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} (z : ZExtension G),
    ∃ (A : GroupScheme (Spec (CommRingCat.of k))) (m : A ⟶ G) (r : A ⟶ z.H),
      IsCentralIsogeny m ∧ r ≫ z.p = m

end Langlands.Stabilization.TwistedElliptic.HasseFinite
