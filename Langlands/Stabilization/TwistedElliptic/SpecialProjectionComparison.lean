import Langlands.Stabilization.TwistedElliptic.SpecialProjectionReduction
import Langlands.Stabilization.TwistedElliptic.EnlargementIndependenceReduction

/-! # Comparison of the rational images of enlarged stable subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

universe u

namespace Enlargement.InnerProjection

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}
  {Y : P.Inner D} {Z : Q.Inner D}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- The stable image is an inner form of the target stable subgroup, and
its quotient map has the same rational kernel torus as the inner projection. -/
structure Comparison (f : InnerProjection Y Z) (y : Geom L.group) where
  J : GroupScheme (Spec (CommRingCat.of F))
  reductive : IsConnectedReductive J
  j : J ⟶ Q.H
  closed : IsClosedSubgroup j
  π : P.I ⟶ J
  square : π ≫ j = P.i ≫ f.base.hom
  e : overClosure J ≅ overClosure Q.I
  conj : e.hom ≫ (bc).map Q.i = (bc).map j ≫
    ((overClosure Q.H).innerIso ((geomEquiv Q.H).symm (GaloisH1.onPoints Q.j y⁻¹))).hom
  descent : ∀ σ : Gal F, ∃ c : Geom Q.I, ∀ x : Geom J,
    geomIso e (σ • x) = c * (σ • geomIso e x) * c⁻¹
  K : CommGroupScheme (Spec (CommRingCat.of F))
  torus : IsTorus K.toGrp
  k : K.toGrp ⟶ Y.B
  l : K.toGrp ⟶ P.I
  ambient : CentralSequence k f.hom
  stable : CentralSequence l π
  compatible : (bc).map k ≫ Y.e.hom = (bc).map (l ≫ P.i)

end Enlargement.InnerProjection

/-- Existence of the comparison for projections above identified points. -/
def SpecialProjectionComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}
    {q r : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
    {N : StableModel L r} {S : TorusResolution N.i}
    {P : Enlargement M R} {Q : Enlargement N S} {Y : P.Inner D} {Z : Q.Inner D}
    (f : Enlargement.InnerProjection Y Z) {y : Geom L.group} (_hy : D.Identifies q r y),
    Nonempty (f.Comparison y)

end Langlands.Stabilization.TwistedElliptic
