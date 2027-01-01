import Langlands.Stabilization.TwistedElliptic.CorrectedEllipticStabilization

/-! # Existence and positivity of the corrected measures -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer Corrected

universe u

/-- The normalized family exists for any corrected indexing. The coefficients,
split measure ratios and class indices are positive for every choice of measures. -/
def CorrectedMeasuresStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L), SplitRegular θ →
    ∀ (ω : Character G) (J : MW.Frame L) (Q : Set (EllipticEndoscopy L))
      (ha : EndoscopicAutomorphismStatement.{u}), Indexing hG D ω J Q ha →
      Nonempty ((B : Q) → Measures hG D ω J B.val ha) ∧
      ∀ (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)
        (m : (B : Q) → Measures hG D ω J B.val ha) (B : Q),
        0 < (m B).base.coefficient M N ∧ 0 < (m B).base.ratio M ∧
          (∀ z : B.val.ConormClasses D ha, 0 < B.val.classIndex D ha z.val) ∧
          ∀ z : Extra hG D ω J B.val ha, 0 < B.val.classIndex D ha z.val

end Langlands.Stabilization.TwistedElliptic
