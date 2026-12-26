import Langlands.Stabilization.TwistedElliptic.SpecialTransport

/-! # Existence of the inner model of a connected enlargement -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- Every connected enlargement `P` of a stable model has an inner model
`Enlargement.Inner P D`: a connected reductive group over `F` with an
isomorphism to `P.H` over the algebraic closure whose Galois descent is
twisted by the image under `P.j` of the cochain `D.u`. -/
def EnlargementInnerStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L) {q : Geom L.group}
    {M : StableModel L q} {R : TorusResolution M.i} (P : Enlargement M R),
    Nonempty (P.Inner D)

end Langlands.Stabilization.TwistedElliptic
