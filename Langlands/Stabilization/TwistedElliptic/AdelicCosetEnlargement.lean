import Langlands.Stabilization.TwistedElliptic.AdelicCosets

/-! # Connected central enlargements for the stable centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Adelic Centralizer

universe u

/-- Every torus resolution of the stable centralizer of a quasi-semisimple rational point
admits a connected central enlargement. -/
def AdelicEnlargementStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p → ∀ R : TorusResolution (stableι hG θ p), Nonempty (AdelicPair R)

end Langlands.Stabilization.TwistedElliptic
