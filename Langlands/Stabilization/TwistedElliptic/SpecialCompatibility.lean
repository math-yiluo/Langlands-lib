import Langlands.Stabilization.TwistedElliptic.SpecialPairsSteps
import Langlands.Stabilization.TwistedElliptic.SpecialBracketReduction

/-! # Compatibility with the two maps to relative classes -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

/-- The two inner abelianizations of the same adelic point have corresponding images. -/
def SpecialAmbientStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (X Y : SpecialData D) (y : Geom L.group)
    (C : X.R.ClassH0 ≃ₜ* Y.R.ClassH0), X.Transports Y y C →
    ∀ g z z', X.R.HasInnerAb D g z → Y.R.HasInnerAb D g z' →
      C (X.R.ambientToClasses z) = Y.R.ambientToClasses z'

/-- The two classes associated to related cosets correspond. -/
def SpecialRelatedStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (X Y : SpecialData D) (y : Geom L.group)
    (C : X.R.ClassH0 ≃ₜ* Y.R.ClassH0), X.Transports Y y C →
    ∀ a b, Enlargement.Related D X.P Y.P y a b → C (X.P.classOf D a) = Y.P.classOf D b

/-- The inner laws imply ambient compatibility, which together with compatibility
for related cosets gives the compatibility of comparisons of special data. -/
def SpecialCompatibilityReductionStatement : Prop :=
  (InnerLawsStatement.{u} → SpecialAmbientStatement.{u}) ∧
    (SpecialAmbientStatement.{u} → SpecialRelatedStatement.{u} → SpecialCompatibleStatement.{u})

end Langlands.Stabilization.TwistedElliptic
