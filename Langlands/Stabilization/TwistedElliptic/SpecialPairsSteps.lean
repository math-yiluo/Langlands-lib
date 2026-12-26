import Langlands.Stabilization.TwistedElliptic.SpecialPairs

/-! # The steps of the functoriality of special point comparisons

Five inputs on identifications of special points and the canonical
comparisons of their relative class groups, and the implication
`SpecialPairsReductionStatement` that derives `SpecialPairsStatement`
from them. The identity and inverse laws of `SpecialPairsStatement` are
not inputs: they follow from existence, composition and
`TorusResolution.canonical_unique`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

/-- Identifications of the points of special data can be reversed with the
inverse conjugator and composed with the product of the conjugators. -/
def SpecialIdentifiesStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (X Y Z : SpecialData D) (y z : Geom L.group),
    D.Identifies X.point Y.point y → D.Identifies Y.point X.point y⁻¹ ∧
      (D.Identifies Y.point Z.point z → D.Identifies X.point Z.point (y * z))

/-- Every identification of the points of two special data carries a
canonical comparison of their relative class groups. -/
def SpecialCanonicalStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (X Y : SpecialData D) (y : Geom L.group),
    D.Identifies X.point Y.point y →
      ∃ C : X.R.ClassH0 ≃ₜ* Y.R.ClassH0, X.R.Canonical Y.R (fun g => y⁻¹ * g * y) C

/-- The canonical comparison for the product of two conjugators is the
composite of the two canonical comparisons. -/
def SpecialComposeStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (X Y Z : SpecialData D) (y z : Geom L.group)
    (C : X.R.ClassH0 ≃ₜ* Y.R.ClassH0) (C' : Y.R.ClassH0 ≃ₜ* Z.R.ClassH0),
    X.Transports Y y C → Y.Transports Z z C' →
      X.R.Canonical Z.R (fun g => (y * z)⁻¹ * g * (y * z)) (C.trans C')

/-- Identified special points have both elliptic or both non-elliptic
stable models. -/
def SpecialEllipticStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (X Y : SpecialData D) (y : Geom L.group),
    D.Identifies X.point Y.point y → (X.Elliptic ↔ Y.Elliptic)

/-- The canonical comparison matches the images of inner abelianization
and the classes of related special cosets. -/
def SpecialCompatibleStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (X Y : SpecialData D) (y : Geom L.group)
    (C : X.R.ClassH0 ≃ₜ* Y.R.ClassH0),
    X.Transports Y y C → X.Compatible Y y C

/-- The five inputs above imply `SpecialPairsStatement`. -/
def SpecialPairsReductionStatement : Prop :=
  SpecialIdentifiesStatement.{u} → SpecialCanonicalStatement.{u} →
    SpecialComposeStatement.{u} → SpecialEllipticStatement.{u} →
    SpecialCompatibleStatement.{u} → SpecialPairsStatement.{u}

end Langlands.Stabilization.TwistedElliptic
