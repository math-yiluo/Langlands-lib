import Langlands.Stabilization.TwistedElliptic.MWRealization
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormSteps

/-! # The MW map characterized by ordinary prenorms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- The stable-class map, characterized by agreement with every prenorm.
The special comparison uses only a special pair at the given point. -/
def MWPrenormRealizationStatement : Prop :=
  PrenormStatement.{u} ∧ PrenormExistenceStatement.{u} ∧
  ∃ h : MWAssociationStatement.{u},
  ∀ {F : Type u} [Field F] [NumberField F] (L : QuasiSplitChart F),
    Nonempty (MW.Frame L) ∧
    ∀ {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
      {θ : G ≅ G} (D : TwistedInnerForm θ L) (A : MW.Frame L),
    ∃ χ : MW.StableClasses hG θ → MW.Stab A D,
      (∀ (r : MW.Semisimple θ) (X : LPair D), X.IsPrenorm r.val →
        χ (MW.cls hG r) = MW.parameter h A X) ∧
      (∀ φ : MW.StableClasses hG θ → MW.Stab A D,
        (∀ (r : MW.Semisimple θ) (X : LPair D), X.IsPrenorm r.val →
          φ (MW.cls hG r) = MW.parameter h A X) → φ = χ) ∧
      (∀ H : MW.Inputs.{u}, χ = MW.chi hG H A D) ∧
      Function.Injective χ ∧
      (∀ (r : MW.Semisimple θ) (Y : AdmissiblePair D), D.SpecialPrenorm r.val Y.base.point →
        χ (MW.cls hG r) = MW.parameter h A Y.base.special.choose) ∧
      (IsQuasiSplit G → MW.InnerTwist θ →
        (∀ p : MW.Parameter A D, ∃ r : MW.Semisimple θ, MW.Realizes p r) ∧
        Function.Bijective χ)

end Langlands.Stabilization.TwistedElliptic
