import Langlands.Stabilization.TwistedElliptic.ObstructionClass

/-! # Langlands' criterion for a global prenorm -/

open CategoryTheory AlgebraicGeometry
open scoped NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- Labesse IV.2.2. The trivial element must occur among the obstruction
classes. The rational point is sought up to conjugation by `G(𝔸_F)`. -/
def LanglandsCriterionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G →
    ∀ {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)
      {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
      (P : Enlargement M R) (δ : Lie.AffinePoints G 𝔸[F]),
      P.LocallyEverywhere D δ → (1 ∈ P.obs D δ ↔ D.HasGlobalPrenorm δ q)

end Langlands.Stabilization.TwistedElliptic
