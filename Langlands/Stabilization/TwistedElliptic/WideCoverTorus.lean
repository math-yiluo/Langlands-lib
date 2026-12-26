import Langlands.Stabilization.TwistedElliptic.AdelicPrenorm

/-! # Geometric adelic points of a reductive group: simply connected cover times maximal torus

Labesse, *Cohomologie, stabilisation et changement de base* (Astérisque 257, 1999),
Proposition 1.6.8.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- For a connected reductive group `H` over a number field `F`, a simply connected cover
`π : C ⟶ D` of its derived subgroup `d : D ⟶ H` and a maximal torus `t : T ⟶ H`, every point of
`H` over `F̄ ⊗_F 𝔸_F` is a product `(π ≫ d)(X) · t(s)` of a point of `C` and a point of `T`
over the same ring. Connected reductivity of `H` is part of
`IsSimplyConnectedDerivedCover d π`. -/
def WideCoverTorusStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {H D C : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (d : D ⟶ H) (π : C ⟶ D) (t : T.toGrp ⟶ H),
    IsSimplyConnectedDerivedCover d π → IsMaximalTorus t →
    ∀ x : WidePoints H, ∃ (X : WidePoints C) (s : WidePoints T.toGrp),
      x = wideMap (π ≫ d) X * wideMap t s

end Langlands.Stabilization.TwistedElliptic
