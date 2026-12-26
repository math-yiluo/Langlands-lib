import Langlands.Stabilization.TwistedElliptic.EndoscopicRestriction

/-! # Aligned resolutions and the torus of a special point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

/-- The common terms of the complexes for `T^θ` and for a torus resolution of a
stable model of `I_q`: the isomorphisms of `Alignment`, before a special point is chosen. -/
structure ResolutionAlignment (T : EndoscopicTorus L) {q : Geom L.group}
    {M : StableModel L q} (R : TorusResolution M.i) where
  cover : T.R.CG ≅ R.CG
  overGroup : cover.hom ≫ R.πG ≫ R.dG = T.R.πG ≫ T.R.dG
  torus : T.R.T.toGrp ≅ R.T.toGrp
  overTorus : torus.hom ≫ R.t = T.R.t
  sc : T.R.Tsc.toGrp ≅ R.Tsc.toGrp
  overSc : sc.hom ≫ R.tsc = T.R.tsc ≫ cover.hom
  square : T.R.r ≫ torus.hom = sc.hom ≫ R.r
  quotient : T.R.V.toGrp ≅ R.V.toGrp
  overQuotient : T.R.v ≫ quotient.hom = torus.hom ≫ R.v

end EndoscopicTorus

/-- Labesse IV.3 (pp. 517–518): for a special point `q` in an elliptic admissible
torus `T`, the stable centralizer `I_q` has a model and a torus resolution built on
the same torus `T`, so that the complexes for `T^θ` and for `I_q` share their terms. -/
def AlignedResolutionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (_hG : IsConnectedReductive G) {θ : G ≅ G}
    (D : TwistedInnerForm θ L) (T : EndoscopicTorus L), T.Elliptic →
    ∀ q : Geom L.group, D.IsSpecialPoint q → q ∈ T.incl.range →
      ∃ (M : StableModel L q) (R : TorusResolution M.i), Nonempty (T.ResolutionAlignment R)

/-- For an elliptic special point `q`, let `S_sc` be the chosen maximal torus in
the simply connected cover of the derived group of `I_q°`. It is anisotropic
and maps into the fixed torus `U_sc = T_sc^θ` of an aligned elliptic torus. -/
def SpecialTorusStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (_hG : IsConnectedReductive G) {θ : G ≅ G}
    (D : TwistedInnerForm θ L) (X : SpecialData D), X.Elliptic →
    ∀ T : EndoscopicTorus L, T.Elliptic → ∀ a : T.Alignment X,
      IsAnisotropic X.R.Ssc.toGrp ∧
        ∃ g : X.R.Ssc.toGrp ⟶ T.Usc.toGrp, g ≫ T.j = X.R.f ≫ a.sc.inv

/-- Labesse II.4.4 (p. 495), the lattice containment: when `κ` is trivial on the
image of the cocharacters of `S_sc`, the map `S_sc → U_sc` factors through the
pre-endoscopic torus of `κ`. -/
def PreFactorStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (_hG : IsConnectedReductive G) {θ : G ≅ G}
    (D : TwistedInnerForm θ L) (X : SpecialData D), X.Elliptic →
    ∀ T : EndoscopicTorus L, T.Elliptic → ∀ (a : T.Alignment X)
      (g : X.R.Ssc.toGrp ⟶ T.Usc.toGrp), g ≫ T.j = X.R.f ≫ a.sc.inv →
      ∀ (κ : T.DualPoint) (P : T.PreTorus κ),
        (∀ ν : Adelic.X X.R.Ssc, κ.val (Multiplicative.ofAdd (ν ≫ geomTorusMap g)) = 1) →
        ∃ j : X.R.Ssc.toGrp ⟶ P.A.toGrp, j ≫ P.i = g

end Langlands.Stabilization.TwistedElliptic
