import Langlands.Stabilization.TwistedElliptic.OrbitMeasure

/-! # Compactness of the adelic component quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- For every smooth affine group scheme `H` over a number field `F`, the space of cosets
`H⁰(𝔸_F) \ H(𝔸_F)` of the image of the adelic points of the identity component `H⁰` is
compact. -/
def AdelicComponentCompactStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (H : GroupScheme (Spec (CommRingCat.of F)))
    [Smooth H.X.hom] [IsAffineHom H.X.hom],
    HasCompactOrbit (identityComponentι H)

end Langlands.Stabilization.TwistedElliptic
