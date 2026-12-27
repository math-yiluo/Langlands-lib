import Langlands.Stabilization.TwistedElliptic.SpecialTransport

/-! # Matched embeddings for the inner enlargement -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- The inner isomorphism admits compatible closed linear embeddings. -/
def InnerMatchedStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
    (P : Enlargement M R) (Y : P.Inner D),
    ∃ (n : ℕ) (ρ : MatrixRepresentation Y.B (Fin n))
      (τ : MatrixRepresentation P.H (Fin n)), Y.Matched ρ τ

end Langlands.Stabilization.TwistedElliptic
