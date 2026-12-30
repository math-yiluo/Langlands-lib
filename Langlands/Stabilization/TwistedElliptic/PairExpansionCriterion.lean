import Langlands.Stabilization.TwistedElliptic.SpecialFiniteness

/-! # The contribution of rational elliptic classes without a special prenorm -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

/-- The total contribution from stable rational elliptic classes with no special
prenorm vanishes, for every system of stable representatives. -/
def PairExpansion.OmittedBlocksVanish : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L), IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)
      (S : Set (EllipticPoint hG θ)), IsSigma hG θ S →
    ∀ (ω : Character G) (f : Test G), TrivialOnRational ω → IsTest hG f →
      (∑' p : {p : S // ¬ ∃ q, D.SpecialPrenorm p.val.val q},
        M.characterBlock N ω f p.val.val) = 0

/-- A criterion for V.3.2 that does not assume general existence of special prenorms. -/
def PairExpansionCriterionStatement : Prop :=
  SpecialPairsStatement.{u} → SpecialMeasureStatement.{u} →
    SpecialComparisonStatement.{u} → PrestabilizationStatement.{u} →
    SpecialFinitenessStatement.{u} →
      (PairExpansionStatement.{u} ↔ PairExpansion.OmittedBlocksVanish.{u})

end Langlands.Stabilization.TwistedElliptic
